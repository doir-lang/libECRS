/// Stratified semi-naive Datalog evaluation, joins, queries, and the `Evaluation` schedule.
module ecrs.datalog.solver;

static import bc.threadpool;
static import ecrs.context;
import ecrs.context : clearComponent, generation, getStorage, hasComponent, inParallel, reserveConcurrentAdds;
static import ecrs.datalog.index;
import ecrs.datalog.index : extendIndexes, forEachSlotTuple, forEachTuple, forEachTupleStarting, holds, indexOn, insertFacts, lookup, sortUnique;
static import ecrs.datalog.program;
import ecrs.datalog.program : contains, derivedIndex, dropStrata, forgetRuns, validateInvariants;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import ecrs.storage;
import ecrs.storage : slotOwnersOf;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : back, clear, concatenate, growToSize, pushBack, removeLast, size, slice;
static import fp.lifecycle;
static import fp.pointer;
static import std.algorithm.sorting;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Wraps a `Program` (and optional `ThreadPool`) as an `ecrs.schedules` schedule, created by `evaluation`.
/// Calling it runs `evaluate` on the context (or any type exposing a `context` member) and returns `true` on `Status.ok`; check `lastStatus` if it returns `false`.
/// Use it to keep derived relations up to date between systems that write base facts and systems that read derived ones.
/// The referenced program must remain alive and at the same address while this schedule is used, and must not run inside a parallel combinator.
///
/// Examples:
/// ---
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.datalog.Program program;
/// scope(exit) ecrs.datalog.free(program);
/// Evaluation schedule = evaluation(program);
/// assert(schedule(context));
/// ---
struct Evaluation {
	/// Program evaluated when this schedule runs.
	ecrs.datalog.program.Program* program;
	/// Optional thread pool for parallel stratum evaluation.
	bc.threadpool.ThreadPool* pool;

	@nogc nothrow:
	/// Evaluates the program against `context`.
	///
	/// Params:
	///   context = Entity-component context.
	///
	/// Returns: True if evaluation finished with `Status.ok`.
	///
	/// Examples:
	/// ---
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// ecrs.datalog.Program program;
	/// scope(exit) ecrs.datalog.free(program);
	/// auto schedule = evaluation(program);
	/// assert(schedule(context));
	/// assert(ecrs.datalog.lastStatus(program) == ecrs.datalog.Status.ok);
	/// ---
	bool opCall(ref ecrs.context.Context context) { return evaluate(*program, context, pool) == ecrs.datalog.program.Status.ok; }

	/// Ditto, over the context a type owns as a `context` member.
	///
	/// Params:
	///   contextLike = Owner value exposing a `context` member.
	///
	/// Returns: True if evaluation finished with `Status.ok`.
	bool opCall(ContextLike)(ref ContextLike contextLike) if (ecrs.schedules.isContextLike!ContextLike) {
		return evaluate(*program, ecrs.schedules.contextOf(contextLike), pool) == ecrs.datalog.program.Status.ok;
	}
}


// --- public API --------------------------------------------------------------

/// Brings all derived relations of `self` up to date in `context`.
/// Rules are grouped into strata and evaluated bottom-up; a stratum only recomputes when at least one of its input relations or relation traits has changed since the last run.
/// If `pool` is provided, joins and large insertions run in parallel across its worker threads.
/// To avoid triggering unnecessary recomputation on the next call, read derived components through a `const` context view.
///
/// Returns `Status.unstratifiable` without modifying `context` if the rules recurse through negation, or `Status.outOfMemory` if allocation fails (leaving derived relations partially updated until a later call succeeds).
///
/// Params:
///   self = Datalog program to evaluate.
///   context = Entity-component context.
///   pool = Optional thread pool for parallel execution.
///
/// Returns: `Status.ok` on success, or an error status if stratification or allocation failed.
///
/// Examples:
/// ---
/// import ecrs.datalog : addRule, createVariables, derived, withArguments;
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// immutable child = ecrs.context.addEntity(context);
/// immutable parent = ecrs.context.addEntity(context);
/// ecrs.context.addComponent!Parent(context, child).related[0] = parent;
/// ecrs.datalog.Program program;
/// scope(exit) ecrs.datalog.free(program);
/// immutable parentRel = ecrs.registry.componentId!Parent();
/// immutable hasParent = program.derived("example.hasParent", 0);
/// mixin(createVariables!("subject", "relative"));
/// assert(program.addRule(hasParent.withArguments(subject), parentRel.withArguments(subject, relative)) == ecrs.datalog.Status.ok);
/// assert(program.evaluate(context) == ecrs.datalog.Status.ok);
/// assert(ecrs.context.hasComponent(context, child, hasParent));
/// assert(!ecrs.context.hasComponent(context, parent, hasParent));
/// ---
ecrs.datalog.program.Status evaluate(ref ecrs.datalog.program.Program self, ref ecrs.context.Context context, bc.threadpool.ThreadPool* pool = null) {
	assert(self.attachedAt is null || self.attachedAt is &self, "program moved since attached");
	assert(self.validateInvariants, "program invariants violated before evaluate");

	self.status = recompute(self, context, pool);

	assert(self.status != ecrs.datalog.program.Status.ok || self.stratified, "evaluation succeeded without strata");
	assert(self.validateInvariants, "program invariants violated after evaluate");
	return self.status;
}

/// Evaluates `self` (using `pool` if given) and then finds every assignment of variables that satisfies all atoms in `body`.
/// Calls `onMatch` on the calling thread with each match's variable bindings until `onMatch` returns `false`.
/// `onMatch` must not modify `context`, and duplicate solutions may be reported if a base relation contains duplicate tuples.
///
/// Returns `Status.invalid` if `body` is malformed (using the same rules as `addRule`), any error returned by `evaluate`, or `Status.outOfMemory` if join allocation fails.
///
/// Params:
///   self = Datalog program to evaluate before querying.
///   context = Entity-component context.
///   body = Query atoms to match against `context`.
///   onMatch = Callback invoked with variable bindings for each match; return false to stop.
///   pool = Optional thread pool for parallel execution.
///
/// Returns: `Status.ok` on success, or an error status on invalid query or out of memory.
///
/// Examples:
/// ---
/// import ecrs.datalog : createVariables, withArguments;
/// import ecrs.relation : asTerm;
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// immutable child = ecrs.context.addEntity(context);
/// immutable parent = ecrs.context.addEntity(context);
/// ecrs.context.addComponent!Parent(context, child).related[0] = parent;
/// ecrs.datalog.Program program;
/// scope(exit) ecrs.datalog.free(program);
/// immutable parentRel = ecrs.registry.componentId!Parent();
/// ecrs.datalog.EntityId found = ecrs.datalog.invalidEntity;
/// mixin(createVariables!("relative"));
/// ecrs.datalog.Atom[1] body = [parentRel.withArguments(child.asTerm, relative)];
/// assert(program.query(context, body[], (bindings) { found = bindings[0]; return true; }) == ecrs.datalog.Status.ok);
/// assert(found == parent);
/// ---
ecrs.datalog.program.Status query(ref ecrs.datalog.program.Program self, ref ecrs.context.Context context, const(ecrs.datalog.program.Atom)[] body, scope ecrs.datalog.program.Emit onMatch, bc.threadpool.ThreadPool* pool = null) @trusted {
	assert(self.validateInvariants, "program invariants violated before query");

	const checked = ecrs.datalog.program.validBody(body);
	if (checked.isNull) return ecrs.datalog.program.Status.invalid;
	immutable variableCount = checked.get;
	assert(variableCount <= body.length * ecrs.datalog.program.maxArity, "more variables than body argument slots");
	if (immutable failure = evaluate(self, context, pool)) return failure;
	immutable before = context.generation;
	immutable joined = join(self, context, body, variableCount, fp.pointer.notFound, null, onMatch);

	assert(context.generation == before, "onMatch changed the store it is reading");
	assert(self.validateInvariants, "program invariants violated after query");
	return joined ? ecrs.datalog.program.Status.ok : ecrs.datalog.program.Status.outOfMemory;
}

/// Creates an `Evaluation` schedule that runs `evaluate(self, context, pool)` when invoked in an `ecrs.schedules` pipeline.
///
/// Params:
///   self = Datalog program to wrap as a schedule.
///   pool = Optional thread pool for parallel execution.
///
/// Returns: `Evaluation` schedule bound to `self` and `pool`.
///
/// Examples:
/// ---
/// static bool writeFacts(ref ecrs.context.Context) @nogc nothrow { return true; }
/// static bool readDerived(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.datalog.Program program;
/// scope(exit) ecrs.datalog.free(program);
/// auto frame = ecrs.schedules.sequential(&writeFacts, evaluation(program), &readDerived);
/// assert(frame(context));
/// ---
Evaluation evaluation(ref ecrs.datalog.program.Program self, bc.threadpool.ThreadPool* pool = null) @trusted {
	assert(self.validateInvariants, "program invariants violated");

	return Evaluation(&self, pool);
}


// --- helpers -----------------------------------------------------------------

private enum size_t cachedIndexes = 8;

// Below this many ids a plan depth remembers the tuples its last key matched; past it, the copy could rival the relation.
private enum size_t memoLimit = 1 << 16;
// A plan depth records its tuples only while at least one call in this many repeats the previous key.
private enum size_t memoRepeatRatio = 8;
// Below this many ids a join or commit is not worth waking the pool: at 512, a 600-round chain closure ran twice as slow.
private enum size_t parallelThreshold = 8192;

// The tuples one plan depth's atom matched for `key`, its arguments' values then, unbound ones `invalidEntity`.
private struct Memo {
	ecrs.registry.EntityId[ecrs.datalog.program.maxArity] key;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) tuples;
	size_t calls = 0, repeats = 0;
	bool valid = false; // `tuples` holds every match for `key`
}

// One rule body being solved, a nested-loop join in `plan` order; `deltaAtom` reads `delta` rather than the store, which is all semi-naive evaluation changes.
private struct Solver {
	ecrs.context.Context* context;
	ecrs.datalog.program.Program* program;
	const(ecrs.datalog.program.Atom)[] body;
	size_t[] plan;
	size_t deltaAtom = fp.pointer.notFound;
	const(ecrs.registry.EntityId)[] delta;
	ecrs.registry.EntityId[] bindings;
	size_t partition = 0, partitions = 1, candidates = 0; // with `partitions` above 1, only every `partitions`-th first-atom candidate is tried
	const(ecrs.datalog.index.ListOrder)[] orders; // per body atom: whether its lists are sorted, as those of a relation this program derives are
	const(ecrs.registry.RelationShape)[] shapes; // per body atom, looked up once, since each lookup takes the registry lock
	ecrs.datalog.index.CachedIndex[cachedIndexes] indexes; // fetched this join; current until it ends
	size_t indexCount = 0;
	bool* seen = null; // closure scratch, one flag per entity id; all false between uses
	Memo[] memos; // per plan depth; the store is fixed for the join, so a memo stays current until it ends
	size_t seenSize = 0;
	bool presplit = false; // the first atom's enumerator already kept only this partition
	bool stopped = false;
	bool failed = false; // an allocation failed; `stopped` is set too
}

private void fail(ref Solver solver) {
	assert(solver.context !is null, "failing solver that was never set up");

	solver.failed = true;
	solver.stopped = true;
}

// `indexOn`, remembered for the rest of the join; taking the lock on every probe was a fifth of a recursive join's time.
private const(ecrs.datalog.program.IndexEntry)[] index(ref Solver solver, ecrs.registry.ComponentId relation, size_t column) @trusted {
	foreach (ref cached; solver.indexes[0 .. solver.indexCount])
		if (cached.relation == relation && cached.column == column) return cached.entries;
	auto built = (*solver.program).indexOn(*solver.context, relation, column);
	if (built.isNull) {
		fail(solver);
		return null;
	}
	if (solver.indexCount < solver.indexes.length) solver.indexes[solver.indexCount++] = built.get;

	assert(solver.indexCount <= solver.indexes.length, "more indexes remembered than capacity");
	return built.get.entries;
}

private ecrs.registry.EntityId valueOf(ref Solver solver, ecrs.relation.Term term) {
	assert(!term.isVariable || term.variableId < solver.bindings.length, "variable past rule bindings");

	return term.isVariable ? solver.bindings[term.variableId] : term.constant;
}

private bool[] seenFlags(ref Solver solver) @trusted {
	immutable entityTotal = solver.context.indexTable.size;
	if (solver.seenSize < entityTotal) {
		auto grown = cast(bool*) fp.pointer.allocator(solver.seen, entityTotal);
		if (grown is null) {
			fail(solver);
			return null;
		}
		solver.seen = grown;
		solver.seen[solver.seenSize .. entityTotal] = false;
		solver.seenSize = entityTotal;
	}

	assert(solver.seenSize >= entityTotal, "scratch flags shorter than entity table");
	return solver.seen[0 .. entityTotal];
}

// Which way `forEachNeighbor` and `reach` follow edges: from owner to target, or back.
private enum Direction { forward, backward }

// Each entity one edge from `entity`: targets going forward, owners going back through the column-1 index, both when symmetric.
// May repeat.
private void forEachNeighbor(ref Solver solver, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, ecrs.registry.EntityId entity, Direction direction, scope void delegate(ecrs.registry.EntityId) @nogc nothrow visit) @trusted {
	assert(shape.columns == 1, "neighbors in non-binary relation");
	assert(entity != ecrs.registry.invalidEntity, "neighbors of invalidEntity");

	const(ecrs.context.Context)* context = solver.context;
	immutable symmetric = (shape.traits & ecrs.registry.RelationTrait.symmetric) != 0;
	if (direction == Direction.forward || symmetric)
		(*context).forEachTuple(relation, shape, entity, (row) {
			if (row[1] != ecrs.registry.invalidEntity) visit(row[1]);
		});
	if (direction == Direction.backward || symmetric)
		foreach (entry; index(solver, relation, 1).lookup(entity)) visit(entry.owner);
}

// Whether `entity` occurs in `relation` at all: the domain `reflexive` ranges over.
private bool inField(ref Solver solver, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, ecrs.registry.EntityId entity) @trusted {
	bool found = false;
	(*solver.context).forEachTuple(relation, shape, entity, (row) { found |= row[1] != ecrs.registry.invalidEntity; });
	return found || index(solver, relation, 1).lookup(entity).length > 0;
}

// Everything `start` relates to under the traits, or is related from going backward, without repeats; the scratch flags are clear again on return.
private fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reach(ref Solver solver, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, ecrs.registry.EntityId start, Direction direction) @trusted {
	auto seen = seenFlags(solver);
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) found;
	void visit(ecrs.registry.EntityId entity) {
		if (entity < seen.length && !seen[entity]) {
			seen[entity] = true;
			if (!found.pushBack(entity)) {
				seen[entity] = false;
				fail(solver);
			}
		}
	}
	forEachNeighbor(solver, relation, shape, start, direction, &visit);
	if (shape.traits & ecrs.registry.RelationTrait.transitive)
		for (size_t i = 0; i < found.size; ++i)
			forEachNeighbor(solver, relation, shape, found[i], direction, &visit);
	if ((shape.traits & ecrs.registry.RelationTrait.reflexive) && inField(solver, relation, shape, start)) visit(start);
	foreach (entity; found.slice) seen[entity] = false;

	assert(found.size <= seen.length, "reached more entities than exist");
	return found;
}

// Calls `visit` with each closure pair agreeing with `atom` and `bindings`, either possibly unbound; with both unbound, walks from every `parts`-th field entity.
private void closure(ref Solver solver, ecrs.registry.ComponentId relation, ecrs.registry.RelationShape shape, ecrs.registry.EntityId source, ecrs.registry.EntityId target, scope ecrs.datalog.index.TupleVisitor visit, size_t part = 0, size_t parts = 1) @trusted {
	ecrs.registry.EntityId[2] pair;
	void walk(ecrs.registry.EntityId from, Direction direction) {
		immutable forward = direction == Direction.forward;
		auto found = reach(solver, relation, shape, from, direction);
		scope(exit) fp.dynarray.free(found);
		foreach (entity; found.slice) {
			if (solver.stopped) return;
			if (forward && target != ecrs.registry.invalidEntity && entity != target) continue;
			pair[0] = forward ? from : entity;
			pair[1] = forward ? entity : from;
			visit(pair[]);
		}
	}
	if (source != ecrs.registry.invalidEntity) return walk(source, Direction.forward);
	if (target != ecrs.registry.invalidEntity) return walk(target, Direction.backward);

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) field;
	scope(exit) fp.dynarray.free(field);
	auto seen = seenFlags(solver);
	void note(ecrs.registry.EntityId entity) {
		if (entity != ecrs.registry.invalidEntity && entity < seen.length && !seen[entity]) {
			seen[entity] = true;
			if (!field.pushBack(entity)) {
				seen[entity] = false;
				fail(solver);
			}
		}
	}
	if (auto storage = (*solver.context).getStorage(relation))
		foreach (slot, slotOwner; (*storage).slotOwnersOf)
			if (slotOwner != ecrs.registry.invalidEntity)
				forEachSlotTuple(*storage, shape, slot, slotOwner, (row) {
					if (row[1] == ecrs.registry.invalidEntity) return;
					note(row[0]);
					note(row[1]);
				});
	foreach (entity; field.slice) seen[entity] = false;
	assert(part < parts, "partition past count");
	foreach (i, entity; field.slice)
		if (i % parts == part) walk(entity, Direction.forward);
}

// Matches an atom with an unbound owner, through an index or a scan, replaying the last key's tuples since outer atoms rebind the same values.
private void solveUnowned(ref Solver solver, size_t depth, const ref ecrs.datalog.program.Atom atom, ecrs.registry.RelationShape shape, ecrs.datalog.index.ListOrder order, scope ecrs.datalog.index.TupleVisitor match) @trusted {
	const(ecrs.context.Context)* context = solver.context;
	assert(depth < solver.memos.length, "memo past rule atoms");
	assert(!atom.negated, "enumerating negated atom");
	auto memo = &solver.memos[depth];
	ecrs.registry.EntityId[ecrs.datalog.program.maxArity] key;
	foreach (column; 0 .. atom.arity) key[column] = valueOf(solver, atom.arguments[column]);
	if (memo.calls++ > 0 && memo.key[0 .. atom.arity] == key[0 .. atom.arity]) {
		++memo.repeats;
		if (memo.valid) {
			immutable stored = memo.tuples.size;
			for (size_t i = 0; i < stored && !solver.stopped; i += atom.arity) match(memo.tuples[i .. i + atom.arity]);
			return;
		}
	}
	memo.valid = memo.repeats * memoRepeatRatio >= memo.calls;
	memo.key = key;
	memo.tuples.clear();
	void record(const(ecrs.registry.EntityId)[] tuple) {
		if (memo.valid && (memo.tuples.size + tuple.length > memoLimit || !memo.tuples.concatenate(tuple))) memo.valid = false;
		match(tuple);
	}
	scope(exit) memo.valid &= !solver.stopped;

	foreach (column; 1 .. atom.arity) {
		if (key[column] == ecrs.registry.invalidEntity) continue;
		if (atom.arity == 2 && (order == ecrs.datalog.index.ListOrder.sorted || !shape.dynamic)) {
			ecrs.registry.EntityId[2] pair;
			pair[1] = key[1];
			foreach (entry; index(solver, atom.relation, 1).lookup(key[1])) {
				pair[0] = entry.owner;
				record(pair[]);
				if (solver.stopped) return;
			}
			return;
		}
		foreach (entry; index(solver, atom.relation, column).lookup(key[column]))
			if (order == ecrs.datalog.index.ListOrder.sorted && column == 1) (*context).forEachTupleStarting(atom.relation, shape, entry.owner, key[column], &record);
			else (*context).forEachTuple(atom.relation, shape, entry.owner, (row) { if (row[column] == key[column]) record(row); });
		return;
	}
	if (auto storage = (*context).getStorage(atom.relation))
		foreach (slot, slotOwner; (*storage).slotOwnersOf)
			if (slotOwner != ecrs.registry.invalidEntity)
				forEachSlotTuple(*storage, shape, slot, slotOwner, &record);
}

private bool holdsAtom(ref Solver solver, const ref ecrs.datalog.program.Atom atom, ecrs.registry.RelationShape shape, ecrs.datalog.index.ListOrder order) @trusted {
	ecrs.registry.EntityId[ecrs.datalog.program.maxArity] tuple;
	foreach (column; 0 .. atom.arity) tuple[column] = valueOf(solver, atom.arguments[column]);
	if (!shape.traits) return (*solver.context).holds(atom.relation, shape, tuple[0 .. atom.arity], order);
	bool found = false;
	closure(solver, atom.relation, shape, tuple[0], tuple[1], (pair) { found = true; });
	return found;
}

private void solveOwnedLeaf(ref Solver solver, ecrs.registry.ComponentId relation, ecrs.registry.EntityId owner, ecrs.relation.VariableId variableId, scope ecrs.datalog.program.Emit emit) @trusted {
	if (auto program = ecrs.context.findComponent(*solver.context, owner, relation)) {
		foreach (related; (*cast(const(fp.dynarray.DynamicArray!(ecrs.registry.EntityId))*) program).slice) {
			if (related == ecrs.registry.invalidEntity) continue;
			solver.bindings[variableId] = related;
			if (!emit(solver.bindings)) {
				solver.stopped = true;
				break;
			}
		}
		solver.bindings[variableId] = ecrs.registry.invalidEntity;
	}
}

// Binds `atom`'s free variables to `tuple`, recording them in `boundHere` for the caller to unbind; false if `tuple` disagrees with `atom`.
private bool bindTuple(ref Solver solver, const ref ecrs.datalog.program.Atom atom, const(ecrs.registry.EntityId)[] tuple, ref ecrs.relation.VariableId[ecrs.datalog.program.maxArity] boundHere, ref size_t boundCount) {
	assert(tuple.length >= atom.arity, "tuple shorter than the atom");

	foreach (column; 0 .. atom.arity) {
		immutable value = tuple[column];
		immutable term = atom.arguments[column];
		if (value == ecrs.registry.invalidEntity) return false;
		if (!term.isVariable) {
			if (term.constant != value) return false;
			continue;
		}
		immutable bound = solver.bindings[term.variableId];
		if (bound == ecrs.registry.invalidEntity) {
			solver.bindings[term.variableId] = value;
			boundHere[boundCount++] = term.variableId;
		} else if (bound != value) return false;
	}
	return true;
}

// bounded: the rule's body, one level per atom of `solver.plan`
private void solve(ref Solver solver, size_t depth, scope ecrs.datalog.program.Emit emit) @trusted {
	assert(depth <= solver.plan.length, "solving past last atom of rule");

	if (solver.stopped) return;
	if (depth == solver.plan.length) {
		if (!emit(solver.bindings)) solver.stopped = true;
		return;
	}
	const atom = &solver.body[solver.plan[depth]];
	const(ecrs.context.Context)* context = solver.context;
	immutable shape = solver.shapes[solver.plan[depth]];

	if (atom.negated) {
		if (!holdsAtom(solver, *atom, shape, solver.orders[solver.plan[depth]])) solve(solver, depth + 1, emit);
		return;
	}

	void match(const(ecrs.registry.EntityId)[] tuple) {
		if (solver.stopped) return;
		if (depth == 0 && solver.partitions > 1 && !solver.presplit && solver.candidates++ % solver.partitions != solver.partition) return;
		ecrs.relation.VariableId[ecrs.datalog.program.maxArity] boundHere;
		size_t boundCount = 0;
		if (bindTuple(solver, *atom, tuple, boundHere, boundCount)) {
			if (depth + 1 == solver.plan.length) {
				if (!emit(solver.bindings)) solver.stopped = true;
			} else solve(solver, depth + 1, emit);
		}
		foreach (i; 0 .. boundCount) solver.bindings[boundHere[i]] = ecrs.registry.invalidEntity;
	}

	if (solver.plan[depth] == solver.deltaAtom) {
		assert(solver.delta.length % atom.arity == 0, "delta is not whole tuples");
		for (size_t i = 0; i + atom.arity <= solver.delta.length; i += atom.arity)
			match(solver.delta[i .. i + atom.arity]);
		return;
	}

	immutable owner = valueOf(solver, atom.arguments[0]);
	if (shape.traits) {
		immutable target = valueOf(solver, atom.arguments[1]);
		if (depth == 0 && owner == ecrs.registry.invalidEntity && target == ecrs.registry.invalidEntity) {
			solver.presplit = true;
			scope(exit) solver.presplit = false;
			closure(solver, atom.relation, shape, owner, target, &match, solver.partition, solver.partitions);
		} else
			closure(solver, atom.relation, shape, owner, target, &match);
		return;
	}
	immutable order = atom.arity > 1 ? solver.orders[solver.plan[depth]] : ecrs.datalog.index.ListOrder.unsorted;
	immutable first = atom.arity > 1 ? valueOf(solver, atom.arguments[1]) : ecrs.registry.invalidEntity;
	if (owner != ecrs.registry.invalidEntity) {
		if (depth > 0 && depth + 1 == solver.plan.length && atom.arity == 2 && shape.dynamic && atom.arguments[1].isVariable && first == ecrs.registry.invalidEntity)
			solveOwnedLeaf(solver, atom.relation, owner, atom.arguments[1].variableId, emit);
		else if (order == ecrs.datalog.index.ListOrder.sorted && first != ecrs.registry.invalidEntity) (*context).forEachTupleStarting(atom.relation, shape, owner, first, &match);
		else (*context).forEachTuple(atom.relation, shape, owner, &match);
		return;
	}

	solveUnowned(solver, depth, *atom, shape, order, &match);
}

// Join order written to `plan`: `first`, then greedily the positive atom with most bound arguments, a bound owner counting most; negations once bound.
private void makePlan(const(ecrs.datalog.program.Atom)[] body, size_t first, size_t variableCount, size_t[] plan) @trusted {
	assert(plan.length == body.length, "plan of wrong length");
	assert(first == fp.pointer.notFound || first < body.length, "plan start past body");
	assert(first == fp.pointer.notFound || !body[first].negated, "plan starting at negated atom");

	mixin fp.pointer.allocateOnStack!(bool, "bound", "variableCount");
	bound[0 .. variableCount] = false;
	mixin fp.pointer.allocateOnStack!(bool, "used", "body.length");
	used[0 .. body.length] = false;

	size_t planned = 0;
	bool isBound(ecrs.relation.Term term) { return !term.isVariable || bound[term.variableId]; }
	void take(size_t i) {
		used[i] = true;
		plan[planned++] = i;
		foreach (term; body[i].arguments[0 .. body[i].arity]) {
			if (term.isVariable) bound[term.variableId] = true;
		}
	}
	void takeReadyNegations() {
		foreach (i, ref atom; body) {
			if (used[i] || !atom.negated) continue;
			bool ready = true;
			foreach (term; atom.arguments[0 .. atom.arity]) ready &= isBound(term);
			if (ready) take(i);
		}
	}

	if (first != fp.pointer.notFound) take(first);
	while (true) {
		takeReadyNegations();
		size_t best = fp.pointer.notFound, bestScore = 0;
		foreach (i, ref atom; body) {
			if (used[i] || atom.negated) continue;
			size_t score = isBound(atom.arguments[0]) ? 2 * ecrs.datalog.program.maxArity : 0;
			foreach (term; atom.arguments[1 .. atom.arity]) score += isBound(term);
			if (best == fp.pointer.notFound || score > bestScore) {
				best = i;
				bestScore = score;
			}
		}
		if (best == fp.pointer.notFound) break;
		take(best);
	}
	takeReadyNegations();

	assert(planned == body.length, "plan missed an atom");
	foreach (i; 0 .. body.length) assert(used[i], "plan left atom unused");
}

// Solves `body`, calling `emit` with each solution's bindings.
// False if allocation fails, possibly after some solutions were emitted.
private bool join(ref ecrs.datalog.program.Program self, ref ecrs.context.Context context, const(ecrs.datalog.program.Atom)[] body, size_t variableCount, size_t deltaAtom, const(ecrs.registry.EntityId)[] delta, scope ecrs.datalog.program.Emit emit, size_t partition = 0, size_t partitions = 1) @trusted {
	assert(partition < partitions, "partition past count");
	assert(deltaAtom == fp.pointer.notFound || deltaAtom < body.length, "delta atom past body");

	// A rule's scratch is a few bytes per atom and variable, so the stack holds it for the duration of the join.
	mixin fp.pointer.allocateOnStack!(size_t, "plan", "body.length");
	makePlan(body, deltaAtom, variableCount, plan[0 .. body.length]);
	mixin fp.pointer.allocateOnStack!(ecrs.registry.EntityId, "bindings", "variableCount");
	bindings[0 .. variableCount] = ecrs.registry.invalidEntity;
	mixin fp.pointer.allocateOnStack!(ecrs.datalog.index.ListOrder, "orders", "body.length");
	foreach (i, ref atom; body) {
		immutable derived = self.derivedRelations.contains(atom.relation);
		orders[i] = derived ? ecrs.datalog.index.ListOrder.sorted : ecrs.datalog.index.ListOrder.unsorted;
	}
	mixin fp.pointer.allocateOnStack!(ecrs.registry.RelationShape, "shapes", "body.length");
	foreach (i, ref atom; body) shapes[i] = ecrs.registry.hooksOf(atom.relation).shape;

	Solver solver;
	solver.context = &context;
	solver.program = &self;
	solver.body = body;
	solver.plan = plan[0 .. body.length];
	solver.deltaAtom = deltaAtom;
	solver.delta = delta;
	solver.bindings = bindings[0 .. variableCount];
	solver.partition = partition;
	solver.partitions = partitions;
	solver.orders = orders[0 .. body.length];
	solver.shapes = shapes[0 .. body.length];
	mixin fp.pointer.allocateOnStack!(Memo, "memos", "body.length");
	foreach (ref memo; memos[0 .. body.length]) memo = Memo.init;
	scope(exit) foreach (ref memo; memos[0 .. body.length]) fp.dynarray.free(memo.tuples);
	solver.memos = memos[0 .. body.length];
	scope(exit) cast(void) fp.pointer.allocator(solver.seen, 0);
	solve(solver, 0, emit);
	return !solver.failed;
}

// Tarjan over the derived relations, edges running from a rule's head to its body; `order[start[k] .. start[k + 1]]` is component k, dependencies first.
private ecrs.datalog.program.Status stratify(const ref ecrs.datalog.program.Program self, ref fp.dynarray.DynamicArray!size_t order, ref fp.dynarray.DynamicArray!size_t start) @trusted {
	immutable derivedCount = self.derivedRelations.size;
	auto scratch = cast(size_t*) fp.pointer.allocator(null, 3 * (derivedCount + 1) * size_t.sizeof);
	if (scratch is null) return ecrs.datalog.program.Status.outOfMemory;
	scope(exit) cast(void) fp.pointer.allocator(scratch, 0);
	auto sccOf = scratch, low = scratch + derivedCount + 1, visit = scratch + 2 * (derivedCount + 1);
	auto onStack = cast(bool*) fp.pointer.allocator(null, derivedCount + 1);
	if (onStack is null) return ecrs.datalog.program.Status.outOfMemory;
	scope(exit) cast(void) fp.pointer.allocator(onStack, 0);
	fp.dynarray.DynamicArray!size_t stack;
	scope(exit) fp.dynarray.free(stack);
	foreach (i; 0 .. derivedCount) {
		visit[i] = fp.pointer.notFound;
		onStack[i] = false;
	}
	size_t counter = 0, sccCount = 0;
	bool grown = true;

	// bounded: the `derivedCount` derived relations, each visited once
	void connect(size_t vertex) {
		assert(vertex < derivedCount, "derived relation index out of bounds");
		assert(counter < derivedCount, "derived relation visited twice");

		visit[vertex] = low[vertex] = counter++;
		grown = grown && stack.pushBack(vertex);
		if (!grown) return;
		onStack[vertex] = true;
		foreach (ref rule; self.rules.slice) {
			if (self.derivedIndex(rule.head.relation) != vertex) continue;
			foreach (ref atom; rule.body.slice) {
				immutable dependency = self.derivedIndex(atom.relation);
				if (dependency == fp.pointer.notFound) continue;
				if (visit[dependency] == fp.pointer.notFound) {
					connect(dependency);
					if (!grown) return;
					if (low[dependency] < low[vertex]) low[vertex] = low[dependency];
				} else if (onStack[dependency] && visit[dependency] < low[vertex])
					low[vertex] = visit[dependency];
			}
		}
		if (low[vertex] != visit[vertex]) return;
		grown = start.pushBack(order.size);
		while (grown) {
			immutable dependency = *stack.back;
			cast(void) stack.removeLast();
			onStack[dependency] = false;
			sccOf[dependency] = sccCount;
			grown = order.pushBack(dependency);
			if (dependency == vertex) break;
		}
		++sccCount;
	}
	foreach (vertex; 0 .. derivedCount) {
		if (grown && visit[vertex] == fp.pointer.notFound) connect(vertex);
	}
	if (!grown || !start.pushBack(order.size)) return ecrs.datalog.program.Status.outOfMemory;
	assert(order.size == derivedCount, "stratification missed or repeated relation");
	assert(stack.size == 0, "stratification left stack non-empty");
	assert(start.size == sccCount + 1, "component starts disagree with count");

	foreach (ref rule; self.rules.slice)
		foreach (ref atom; rule.body.slice) {
			immutable dependency = self.derivedIndex(atom.relation);
			if (atom.negated && dependency != fp.pointer.notFound && sccOf[dependency] == sccOf[self.derivedIndex(rule.head.relation)])
				return ecrs.datalog.program.Status.unstratifiable;
		}
	return ecrs.datalog.program.Status.ok;
}

// Rebuilds `self.strata` from the rules, every one yet to run.
// Returns what `stratify` does, leaving no strata unless it succeeds.
private ecrs.datalog.program.Status buildStrata(ref ecrs.datalog.program.Program self) @trusted {
	self.dropStrata();
	fp.dynarray.DynamicArray!size_t order, start;
	scope(exit) { fp.dynarray.free(order); fp.dynarray.free(start); }
	if (immutable failure = stratify(self, order, start)) return failure;
	foreach (component; 0 .. start.size - 1) {
		auto members = order[start[component] .. start[component + 1]];
		if (!self.strata.pushBack(ecrs.datalog.program.Stratum.init)) {
			self.dropStrata();
			return ecrs.datalog.program.Status.outOfMemory;
		}
		auto stratum = self.strata.back;
		bool note(ecrs.registry.ComponentId relation) { return stratum.inputs.contains(relation) || stratum.inputs.pushBack(relation); }
		bool built = stratum.members.concatenate(members);
		foreach (derivedIndex; members) built = built && note(self.derivedRelations[derivedIndex]);
		foreach (ref rule; self.rules.slice)
			if (stratum.members.contains(self.derivedIndex(rule.head.relation)))
				foreach (ref atom; rule.body.slice) built = built && note(atom.relation);
		if (!built) {
			self.dropStrata();
			return ecrs.datalog.program.Status.outOfMemory;
		}
	}
	self.stratified = true;

	assert(self.validateInvariants, "strata do not cover derived relations once each");
	return ecrs.datalog.program.Status.ok;
}

// One partition of one rule's join for one round, buffering the head tuples it derives, so tasks share nothing they write.
private struct Task {
	ecrs.datalog.program.Program* program;
	const(ecrs.datalog.program.Rule)* rule;
	size_t deltaAtom;
	const(ecrs.registry.EntityId)[] delta;
	size_t partition, partitions;
	size_t member; // the head relation's position in the stratum
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) output;
	bool failed = false;
}

private bool runTask(ref ecrs.context.Context context, ref Task task) @trusted {
	assert(task.program !is null, "task has no program");
	assert(task.rule !is null, "task has no rule");
	assert(task.partition < task.partitions, "task partition past count");

	const head = &task.rule.head;
	bool buffered = true;
	// Head tuples reach `output` in batches, sparing each one a dynarray append's checks.
	ecrs.registry.EntityId[128 * ecrs.datalog.program.maxArity] pending;
	size_t used = 0;
	immutable joined = join(*task.program, context, task.rule.body.slice, task.rule.variableCount, task.deltaAtom, task.delta, (bindings) {
		if (used + head.arity > pending.length) {
			buffered = task.output.concatenate(pending[0 .. used]);
			used = 0;
		}
		foreach (column, term; head.arguments[0 .. head.arity]) pending[used + column] = term.isVariable ? bindings[term.variableId] : term.constant;
		used += head.arity;
		return buffered;
	}, task.partition, task.partitions);
	buffered = buffered && task.output.concatenate(pending[0 .. used]);
	task.failed = !joined || !buffered;

	assert(task.failed || task.output.size % head.arity == 0, "task output is not whole tuples");
	return !task.failed;
}

// One owner bucket of a parallel commit, so buckets write disjoint entities' lists.
private struct Bucket {
	ecrs.registry.ComponentId relation;
	size_t arity;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) rows;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta;
	size_t newOwners = 0; // owners in `rows` without a list yet
}

// Sorts `bindings`'s rows and counts the lists inserting them will add, which concurrent writes must prepare for.
private bool sortBucket(ref ecrs.context.Context context, ref Bucket bucket) @trusted {
	assert(bucket.arity > 1, "bucket of unary facts");
	assert(bucket.newOwners == 0, "bucket sorted twice");

	if (!bucket.rows.sortUnique(bucket.arity)) return false;
	for (size_t offset = 0; offset < bucket.rows.size; offset += bucket.arity)
		if ((offset == 0 || bucket.rows[offset] != bucket.rows[offset - bucket.arity]) && !context.hasComponent(bucket.rows[offset], bucket.relation)) ++bucket.newOwners;

	assert(bucket.newOwners * bucket.arity <= bucket.rows.size, "more new owners than rows");
	return true;
}

// wrapper: the per-item function a parallel schedule needs by name
private bool insertBucket(ref ecrs.context.Context context, ref Bucket bucket) @trusted {
	immutable inserted = context.insertFacts(bucket.relation, bucket.rows.slice, bucket.delta);

	assert(!inserted || bucket.delta.size <= bucket.rows.size, "bucket delta longer than rows");
	return inserted;
}

// `sortUnique` and `insertFacts` across `pool`, buckets holding disjoint owners, so each owner's list is created and written by one thread under concurrent writes.
private bool insertInParallel(ref ecrs.context.Context context, bc.threadpool.ThreadPool* pool, size_t parts, ecrs.registry.ComponentId relation, size_t arity, const fp.dynarray.DynamicArray!Task tasks, size_t member, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) delta) @trusted {
	assert(parts > 1, "parallel insert of one part");
	assert(arity > 1, "parallel insert of unary facts");

	auto buckets = fp.dynarray.create!Bucket(parts);
	if (buckets.isNull) return false;
	scope(exit) fp.dynarray.free(buckets);
	foreach (ref bucket; buckets.slice) bucket = Bucket(relation, arity);
	foreach (ref task; tasks.slice) {
		if (task.member != member) continue;
		immutable outputSize = task.output.size;
		for (size_t offset = 0; offset < outputSize; offset += arity)
			if (!buckets[(task.output[offset] * 0x9E3779B1u >> 7) % parts].rows.concatenate(task.output[offset .. offset + arity])) return false;
	}

	if (!ecrs.schedules.parallel!sortBucket(context, pool, buckets.slice)) return false;
	size_t newOwners = 0;
	foreach (ref bucket; buckets.slice) newOwners += bucket.newOwners;
	if (!context.reserveConcurrentAdds(relation, newOwners)) return false;
	if (!ecrs.schedules.concurrentWrites(context, ecrs.schedules.parallel!insertBucket(pool, buckets.slice))) return false;
	foreach (ref bucket; buckets.slice)
		if (!delta.concatenate(bucket.delta.slice)) return false;

	assert(delta.size % arity == 0, "delta is not whole tuples");
	return true;
}

// One stratum's semi-naive state: what the last round added to each member, and the next round's tasks, whose joins read one fixed store.
private struct Rounds {
	ecrs.datalog.program.Program* program;
	const(size_t)[] members; // indexes into `program.derivedRelations`
	bc.threadpool.ThreadPool* pool;
	size_t partitions;
	fp.dynarray.DynamicArray!(fp.dynarray.DynamicArray!(ecrs.registry.EntityId)) delta; // per member
	fp.dynarray.DynamicArray!Task tasks;
	bool wide = false; // some task this round is split across the pool
}

private void free(ref Rounds self) @trusted {
	fp.dynarray.free(self.delta);
	fp.dynarray.free(self.tasks);

	assert(!self.wide, "rounds freed in middle of wide round");
}

private size_t member(const ref Rounds self, ecrs.registry.ComponentId relation) {
	assert(self.members.length < fp.pointer.allocationRefused, "member index could read as sentinel");

	immutable derivedIndex = (*self.program).derivedIndex(relation);
	return fp.algorithms.find(self.members, derivedIndex);
}

private bool schedule(ref Rounds self, const(ecrs.datalog.program.Rule)* rule, size_t deltaAtom, const(ecrs.registry.EntityId)[] deltaFacts) {
	assert(member(self, rule.head.relation) != fp.pointer.notFound, "scheduling rule whose head is outside stratum");
	assert(deltaAtom == fp.pointer.notFound || deltaAtom < rule.body.size, "delta atom past body");

	immutable smallDelta = deltaAtom != fp.pointer.notFound && deltaFacts.length < parallelThreshold;
	immutable split = smallDelta ? 1 : self.partitions;
	foreach (part; 0 .. split)
		if (!self.tasks.pushBack(Task(self.program, rule, deltaAtom, deltaFacts, part, split, member(self, rule.head.relation)))) return false;
	self.wide |= split > 1;
	return true;
}

private bool dispatch(ref ecrs.context.Context context, ref Rounds self) @trusted {
	scope(exit) self.wide = false;
	auto all = self.tasks.slice;
	return self.wide ? ecrs.schedules.parallel!runTask(context, self.pool, all) : ecrs.schedules.sequential!runTask(context, all);
}

// Inserts what the round's tasks derived, making it the next round's delta.
// False if allocation fails.
private bool commit(ref ecrs.context.Context context, ref Rounds self) @trusted {
	foreach (i; 0 .. self.members.length) {
		immutable relation = self.program.derivedRelations[self.members[i]];
		immutable arity = 1 + ecrs.registry.hooksOf(relation).shape.columns;
		self.delta[i].clear();
		immutable before = context.generation(relation);
		size_t total = 0;
		foreach (ref task; self.tasks.slice)
			if (task.member == i) total += task.output.size;
		bool inserted;
		if (self.partitions > 1 && total >= parallelThreshold && arity > 1)
			inserted = insertInParallel(context, self.pool, self.partitions, relation, arity, self.tasks, i, self.delta[i]);
		else {
			fp.dynarray.DynamicArray!(ecrs.registry.EntityId) rows;
			scope(exit) fp.dynarray.free(rows);
			inserted = true;
			foreach (ref task; self.tasks.slice)
				if (task.member == i) inserted = inserted && rows.concatenate(task.output.slice);
			inserted = inserted && rows.sortUnique(arity) && context.insertFacts(relation, rows.slice, self.delta[i]);
		}
		if (!inserted) return false;
		assert(self.delta[i].size <= total, "delta longer than round derived");
		(*self.program).extendIndexes(context, relation, before, self.delta[i], arity);
	}
	self.tasks.clear();

	assert(self.tasks.size == 0, "tasks left after committing round");
	return true;
}

// Every rule of the stratum, in full.
private bool firstRound(ref ecrs.context.Context context, ref Rounds self) @trusted {
	foreach (ref rule; self.program.rules.slice)
		if (member(self, rule.head.relation) != fp.pointer.notFound && !schedule(self, &rule, fp.pointer.notFound, null)) return false;
	return dispatch(context, self) && commit(context, self);
}

// Each rule joined against what the last round added to a relation it reads, once per such atom.
private bool nextRound(ref ecrs.context.Context context, ref Rounds self) @trusted {
	foreach (ref rule; self.program.rules.slice) {
		if (member(self, rule.head.relation) == fp.pointer.notFound) continue;
		// A closure can pair an old fact with a new one, which no delta shows, so rules reading a grown trait relation rerun fully.
		bool rerun = false;
		foreach (ref atom; rule.body.slice) {
			immutable memberIndex = member(self, atom.relation);
			rerun |= !atom.negated && memberIndex != fp.pointer.notFound && ecrs.registry.hooksOf(atom.relation).shape.traits != 0
				&& self.delta[memberIndex].size > 0;
		}
		if (rerun) {
			if (!schedule(self, &rule, fp.pointer.notFound, null)) return false;
			continue;
		}
		foreach (i, ref atom; rule.body.slice) {
			immutable memberIndex = member(self, atom.relation);
			if (atom.negated || memberIndex == fp.pointer.notFound || self.delta[memberIndex].size == 0) continue;
			if (!schedule(self, &rule, i, self.delta[memberIndex].slice)) return false;
		}
	}
	return dispatch(context, self) && commit(context, self);
}

// Semi-naive evaluation of one stratum: a first round, then rounds until one leaves the members' generations unchanged.
// False if allocation fails.
private bool evaluateStratum(ref ecrs.datalog.program.Program self, ref ecrs.context.Context context, const(size_t)[] members, bc.threadpool.ThreadPool* pool) @trusted {
	immutable memberCount = members.length;
	assert(memberCount > 0, "stratum has no members");
	foreach (derivedIndex; members) assert(derivedIndex < self.derivedRelations.size, "stratum member past derived relations");
	Rounds[1] rounds;
	rounds[0] = Rounds(&self, members, pool, pool is null ? 1 : bc.threadpool.workerCount(pool));
	scope(exit) free(rounds[0]);
	if (rounds[0].delta.growToSize(memberCount) is null) return false;
	auto watched = cast(size_t*) fp.pointer.allocator(null, memberCount * size_t.sizeof);
	if (watched is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(watched, 0);
	foreach (i; 0 .. memberCount) watched[i] = self.derivedRelations[members[i]];
	return ecrs.schedules.sequential(context, ecrs.schedules.sequential!firstRound(rounds[]), ecrs.schedules.untilStable(ecrs.schedules.sequential!nextRound(rounds[]), watched[0 .. memberCount]));
}

// A stratum's evaluation as a schedule: its members cleared, then derived afresh.
private struct StratumRun {
	ecrs.datalog.program.Program* program;
	const(ecrs.datalog.program.Stratum)* stratum;
	bc.threadpool.ThreadPool* pool;

	@nogc nothrow:
	bool opCall(ref ecrs.context.Context context) @trusted {
		assert(program !is null, "running no program");
		assert(stratum !is null, "running no stratum");

		const(size_t)[] members = stratum.members.slice;
		foreach (derivedIndex; members)
			if (!context.clearComponent(program.derivedRelations[derivedIndex])) return false;
		return evaluateStratum(*program, context, members, pool);
	}
}

// `evaluate`'s work, apart from recording the failure it returns.
private ecrs.datalog.program.Status recompute(ref ecrs.datalog.program.Program self, ref ecrs.context.Context context, bc.threadpool.ThreadPool* pool) @trusted {
	assert(!context.inParallel, "Datalog evaluation writes the store; run outside parallel schedules");

	if (!self.stratified)
		if (immutable failure = buildStrata(self)) return failure;
	immutable epoch = ecrs.registry.traitsGeneration();
	if (self.traitsSeen != epoch) {
		self.forgetRuns();
		self.traitsSeen = epoch;
	}

	// wrapper: per-item step for ecrs.schedules.sequential
	bool runStratum(ref ecrs.context.Context context, ref ecrs.datalog.program.Stratum stratum) {
		return ecrs.schedules.whenChanged(context, StratumRun(&self, &stratum, pool), stratum.seen, stratum.inputs.slice);
	}

	assert(self.stratified, "evaluating unstratified program");
	return ecrs.schedules.sequential!runStratum(context, self.strata.slice) ? ecrs.datalog.program.Status.ok : ecrs.datalog.program.Status.outOfMemory;
}


version(unittest) {
	import ecrs.datalog.program : addRule, attach, derived, detach, lastStatus, negate, withArguments;

	private alias Parent = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	private struct Person {}

	private struct Family {
		ecrs.context.Context context;
		ecrs.registry.EntityId bart, lisa, homer, marge, abraham, jackie;
	}

	private Family makeFamily() {
		Family family;
		family.context = ecrs.context.create();
		ecrs.registry.EntityId*[6] all = [&family.bart, &family.lisa, &family.homer, &family.marge, &family.abraham, &family.jackie];
		foreach (entity; all) {
			*entity = ecrs.context.addEntity(family.context);
			assert(ecrs.context.addComponent!Person(family.context, *entity) !is null, "component was added");
		}
		void parents(ecrs.registry.EntityId child, ecrs.registry.EntityId[] parentsOfChild...) {
			foreach (parent; parentsOfChild) assert(ecrs.context.ensureComponent!Parent(family.context, child).related.pushBack(parent), "appended related entity to relation component");
		}
		parents(family.bart, family.homer, family.marge);
		parents(family.lisa, family.homer, family.marge);
		parents(family.homer, family.abraham);
		parents(family.marge, family.jackie);
		return family;
	}

	// The sorted distinct values of variable `variable` over the solutions of `body`.
	private fp.dynarray.DynamicArray!(ecrs.registry.EntityId) solutions(ref ecrs.datalog.program.Program program, ref ecrs.context.Context context, size_t variable, const(ecrs.datalog.program.Atom)[] body...) @trusted {
		fp.dynarray.DynamicArray!(ecrs.registry.EntityId) found;
		immutable failure = query(program, context, body, (bindings) {
			assert(found.pushBack(bindings[variable]), "solution recorded");
			return true;
		});
		assert(failure == ecrs.datalog.program.Status.ok, "operation completed with Status.ok");
		immutable foundCount = found.size;
		if (foundCount == 0) return found;
		std.algorithm.sorting.sort(found.slice);
		size_t kept = 1;
		foreach (i; 1 .. foundCount) {
			if (found[i] != found[kept - 1]) found[kept++] = found[i];
		}
		cast(void) found.removeLast(foundCount - kept);
		return found;
	}

	private bool sameSet(fp.dynarray.DynamicArray!(ecrs.registry.EntityId) found, const(ecrs.registry.EntityId)[] expected...) @trusted {
		scope(exit) fp.dynarray.free(found);
		ecrs.registry.EntityId[16] sorted;
		fp.lifecycle.copy(sorted[0 .. expected.length], expected);
		std.algorithm.sorting.sort(sorted[0 .. expected.length]);
		return found.slice == sorted[0 .. expected.length];
	}

	private size_t count(ref ecrs.datalog.program.Program program, ref ecrs.context.Context context, const(ecrs.datalog.program.Atom)[] body...) {
		size_t matches = 0;
		assert(query(program, context, body, (bindings) { ++matches; return true; }) == ecrs.datalog.program.Status.ok, "datalog query succeeded");
		return matches;
	}

	// Every fact of a binary relation, packed and sorted, since storage order depends on insertion order, which partitioning changes.
	private fp.dynarray.DynamicArray!ulong dump(ref ecrs.datalog.program.Program program, ref ecrs.context.Context context, ecrs.registry.ComponentId relation, bc.threadpool.ThreadPool* pool) @trusted {
		fp.dynarray.DynamicArray!ulong out_;
		ecrs.datalog.program.Atom[1] all = [relation.withArguments(ecrs.datalog.program.variable(0), ecrs.datalog.program.variable(1))];
		assert(query(program, context, all[], (bindings) {
			assert(out_.pushBack((cast(ulong) bindings[0] << 32) | bindings[1]), "fact recorded");
			return true;
		}, pool) == ecrs.datalog.program.Status.ok, "dumping the relation's facts succeeded");
		if (!out_.isNull) std.algorithm.sorting.sort(out_.slice);
		return out_;
	}
}

@system unittest {
	// Rejections: recursion through negation, unsafe variables, arity mismatches, heads the program does not derive, and a name reused with another shape.
	static import fp.testing;
	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);

	immutable person = ecrs.registry.componentId!Person();
	immutable parent = ecrs.registry.componentId!Parent();
	immutable first = program.derived("test.datalog.a", 0);
	immutable second = program.derived("test.datalog.b", 0);
	mixin(ecrs.datalog.program.createVariables!("subject", "relative"));

	assert(program.addRule(first.withArguments(subject), person.withArguments(subject), second.withArguments(subject).negate) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.addRule(second.withArguments(subject), person.withArguments(subject), first.withArguments(subject).negate) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.lastStatus == ecrs.datalog.program.Status.ok, "addRule records Status.ok");
	assert(program.evaluate(context) == ecrs.datalog.program.Status.unstratifiable, "unstratifiable program rejected");
	assert(program.lastStatus == ecrs.datalog.program.Status.unstratifiable, "evaluate records the unstratifiable status");
	assert(!evaluation(program)(context), "an unstratifiable program's schedule fails");
	assert(program.lastStatus == ecrs.datalog.program.Status.unstratifiable, "the schedule records the unstratifiable status");

	assert(program.addRule(first.withArguments(relative), person.withArguments(subject)) == ecrs.datalog.program.Status.invalid, "invalid datalog rule was rejected"); // head variable unbound
	assert(program.addRule(first.withArguments(subject), person.withArguments(subject), second.withArguments(relative).negate) == ecrs.datalog.program.Status.invalid, "invalid datalog rule was rejected"); // negated variable unbound
	assert(program.addRule(first.withArguments(subject), parent.withArguments(subject)) == ecrs.datalog.program.Status.invalid, "invalid datalog rule was rejected"); // parent has a column
	assert(program.addRule(person.withArguments(subject), first.withArguments(subject)) == ecrs.datalog.program.Status.invalid, "invalid datalog rule was rejected"); // base relation as head
	assert(program.addRule(first.withArguments(subject).negate, person.withArguments(subject)) == ecrs.datalog.program.Status.invalid, "invalid datalog rule was rejected");
	assert(program.derived("test.datalog.a", 1) == fp.pointer.notFound, "derived relation shape mismatch returns notFound");
	assert(program.derived("test.datalog.a", 0) == first, "derived relation returns existing id");
	// A name too long for the stack buffer is copied to the heap to be terminated, and that copy can be refused.
	static immutable longName = "test.datalog." ~ "long-name-past-the-stack-buffer-of-derive-" ~ "long-name-past-the-stack-buffer-of-derive-" ~ "long-name-past-the-stack-buffer-of-derive-";
	static assert(longName.length >= 128, "test relation name exceeds inline buffer length");
	auto previous = fp.testing.limitAllocations(0);
	assert(program.derived(longName, 0) == fp.pointer.notFound, "a refused copy of a long name fails the registration");
	fp.testing.restoreAllocator(previous);
	immutable long_ = program.derived(longName, 0);
	assert(long_ != fp.pointer.notFound, "a long name registers once the heap copy succeeds");
	assert(program.derived(longName, 0) == long_, "a registered long name returns its id again");

	// Every allocation addRule makes can fail, leaving the program as it was.
	immutable rules = program.rules.size;
	immutable third = program.derived("test.datalog.c", 0);
	foreach (allowed; 0 .. 16) {
		previous = fp.testing.limitAllocations(allowed);
		immutable failure = program.addRule(third.withArguments(subject), parent.withArguments(subject, relative));
		fp.testing.restoreAllocator(previous);
		if (failure == ecrs.datalog.program.Status.ok) break;
		assert(failure == ecrs.datalog.program.Status.outOfMemory, "allocation refusal reported outOfMemory");
		assert(program.rules.size == rules, "a refused addRule leaves the rules unchanged");
	}
	assert(program.rules.size == rules + 1, "addRule within budget adds one rule");
}

@system unittest {
	// Renumbering reaches the rule constants through `attach`, and derived facts are recomputed under the new ids.
	auto family = makeFamily();
	scope(exit) ecrs.context.free(family.context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);
	assert(family.context.attach(program), "program attached to context");

	immutable parent = ecrs.registry.componentId!Parent();
	immutable ofHomer = program.derived("test.datalog.childOfHomer", 0);
	mixin(ecrs.datalog.program.createVariables!("subject"));
	assert(program.addRule(ofHomer.withArguments(subject), parent.withArguments(subject, ecrs.relation.Term(family.homer))) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(sameSet(solutions(program, family.context, 0, ofHomer.withArguments(subject)), family.bart, family.lisa), "Bart and Lisa are Homer's children");

	assert(ecrs.context.swapEntities(family.context, family.bart, family.homer), "entities were swapped");
	assert(sameSet(solutions(program, family.context, 0, ofHomer.withArguments(subject)), family.homer, family.lisa), "after the swap the rule constant follows Homer to Bart's old id");

	assert(family.context.detach(program), "program detached from context");
	assert(!family.context.detach(program), "detaching unattached program returns false");
}

@system unittest {
	// Transitive closure over a base dynamic relation, queried from either end: a bound owner reads the store directly, a bound target goes through the index.
	static import fp.testing;
	auto family = makeFamily();
	scope(exit) ecrs.context.free(family.context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);

	immutable parent = ecrs.registry.componentId!Parent();
	immutable ancestor = program.derived("test.datalog.ancestor", 1);
	mixin(ecrs.datalog.program.createVariables!("subject", "relative", "other"));
	assert(program.addRule(ancestor.withArguments(subject, relative), ecrs.datalog.program.atom!Parent(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.addRule(ancestor.withArguments(subject, other), ecrs.datalog.program.withArguments!Parent(subject, relative), ancestor.withArguments(relative, other)) == ecrs.datalog.program.Status.ok, "datalog rule added");

	assert(sameSet(solutions(program, family.context, 1, ancestor.withArguments(ecrs.relation.Term(family.bart), relative)), family.homer, family.marge, family.abraham, family.jackie), "Bart's ancestors, read from the bound owner");
	assert(sameSet(solutions(program, family.context, 0, ancestor.withArguments(subject, ecrs.relation.Term(family.abraham))), family.bart, family.lisa, family.homer), "Abraham's descendants, read through the index");
	assert(sameSet(solutions(program, family.context, 0, ancestor.withArguments(subject, ecrs.relation.Term(family.bart)))), "Bart has no descendants");

	// The derived facts are ordinary components.
	assert(family.context.hasComponent(family.bart, ancestor), "entity has component");
	assert(!family.context.hasComponent(family.abraham, ancestor), "entity does not have component");

	// Incremental: an unchanged store is not re-evaluated; a base change is, and retracts facts it leaves unsupported.
	immutable before = family.context.generation(ancestor);
	assert(program.evaluate(family.context) == ecrs.datalog.program.Status.ok, "datalog program evaluated cleanly");
	assert(family.context.generation(ancestor) == before, "storage generation stayed unchanged");

	ecrs.registry.EntityId adam = ecrs.context.addEntity(family.context);
	assert(ecrs.context.ensureComponent!Parent(family.context, family.abraham).related.pushBack(adam), "appended related entity to relation component");
	assert(sameSet(solutions(program, family.context, 1, ancestor.withArguments(ecrs.relation.Term(family.lisa), relative)), family.homer, family.marge, family.abraham, family.jackie, adam), "a new base fact extends Lisa's ancestors");

	assert(ecrs.context.removeComponent!Parent(family.context, family.homer), "component was removed");
	assert(sameSet(solutions(program, family.context, 1, ancestor.withArguments(ecrs.relation.Term(family.lisa), relative)), family.homer, family.marge, family.jackie), "a removed base fact retracts what no longer follows");

	// Every allocation evaluation makes can fail, reported as such; the next evaluation still derives everything.
	assert(ecrs.context.ensureComponent!Parent(family.context, family.homer).related.pushBack(family.abraham), "appended related entity to relation component");
	bool evaluated = false;
	foreach (allowed; 0 .. 1024) {
		auto previous = fp.testing.limitAllocations(allowed);
		immutable failure = program.evaluate(family.context);
		fp.testing.restoreAllocator(previous);
		if (failure == ecrs.datalog.program.Status.ok) {
			evaluated = true;
			break;
		}
		assert(failure == ecrs.datalog.program.Status.outOfMemory, "allocation refusal reported outOfMemory");
	}
	assert(evaluated, "evaluation succeeded within the allocation budget");
	assert(sameSet(solutions(program, family.context, 1, ancestor.withArguments(ecrs.relation.Term(family.lisa), relative)), family.homer, family.marge, family.abraham, family.jackie, adam), "the evaluation after refusals derives every ancestor");
	// So can every allocation of a first evaluation, which also builds the strata.
	{
		ecrs.datalog.program.Program fresh;
		scope(exit) ecrs.datalog.program.free(fresh);
		immutable reach = fresh.derived("test.datalog.reach", 1);
		assert(fresh.addRule(reach.withArguments(subject, relative), parent.withArguments(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
		assert(fresh.addRule(reach.withArguments(subject, other), parent.withArguments(subject, relative), reach.withArguments(relative, other)) == ecrs.datalog.program.Status.ok, "datalog rule added");
		bool built = false;
		foreach (allowed; 0 .. 1024) {
			auto previous = fp.testing.limitAllocations(allowed);
			immutable failure = fresh.evaluate(family.context);
			fp.testing.restoreAllocator(previous);
			if (failure == ecrs.datalog.program.Status.ok) {
				built = true;
				break;
			}
			assert(failure == ecrs.datalog.program.Status.outOfMemory, "allocation refusal reported outOfMemory");
		}
		assert(built, "a first evaluation succeeded within the allocation budget");
		assert(sameSet(solutions(fresh, family.context, 1, reach.withArguments(ecrs.relation.Term(family.lisa), relative)), family.homer, family.marge, family.abraham, family.jackie, adam), "the first evaluation after refusals derives every ancestor");
	}

	// A repeated index key whose tuples outgrow `memoLimit` is looked up afresh each time rather than replayed from a partial memo.
	{
		alias Outer = ecrs.relation.Relation!1;
		auto context = ecrs.context.create();
		scope(exit) ecrs.context.free(context);
		immutable hub = ecrs.context.addEntity(context);
		foreach (i; 0 .. 3) {
			immutable entity = ecrs.context.addEntity(context);
			assert(entity != ecrs.registry.invalidEntity, "addEntity gave a live id");
			ecrs.context.addComponent!Outer(context, entity).related[0] = hub;
		}
		enum owners = memoLimit / 2 + 1;
		foreach (i; 0 .. owners) {
			immutable entity = ecrs.context.addEntity(context);
			assert(entity != ecrs.registry.invalidEntity, "addEntity gave a live id");
			assert(ecrs.context.ensureComponent!Parent(context, entity).related.pushBack(hub), "hub appended as a parent");
		}
		ecrs.datalog.program.Program outerProgram;
		scope(exit) ecrs.datalog.program.free(outerProgram);
		assert(count(outerProgram, context, ecrs.registry.componentId!Outer().withArguments(subject, relative), parent.withArguments(other, relative)) == 3 * owners, "a repeated key past memoLimit still finds every match");
	}
}

@system unittest {
	// Stratified negation over unary relations: a derived tag, and a base tag, `Person`, as the positive guard.
	auto family = makeFamily();
	scope(exit) ecrs.context.free(family.context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);

	immutable parent = ecrs.registry.componentId!Parent();
	immutable person = ecrs.registry.componentId!Person();
	immutable hasParent = program.derived("test.datalog.hasParent", 0);
	immutable root = program.derived("test.datalog.root", 0);
	mixin(ecrs.datalog.program.createVariables!("subject", "relative"));
	assert(program.addRule(hasParent.withArguments(subject), parent.withArguments(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.addRule(root.withArguments(subject), person.withArguments(subject), hasParent.withArguments(subject).negate) == ecrs.datalog.program.Status.ok, "datalog rule added");

	assert(sameSet(solutions(program, family.context, 0, root.withArguments(subject)), family.abraham, family.jackie), "Abraham and Jackie are the roots");

	// A callback returning false stops a join whose last atom lists a bound owner's targets.
	size_t heard = 0;
	ecrs.datalog.program.Atom[2] parentsOfPeople = [person.withArguments(subject), parent.withArguments(subject, relative)];
	immutable stopped = query(program, family.context, parentsOfPeople[], (bindings) {
		++heard;
		return false;
	});
	assert(stopped == ecrs.datalog.program.Status.ok, "a stopped query still succeeds");
	assert(heard == 1, "the query stopped at the first solution");
	assert(sameSet(solutions(program, family.context, 0, person.withArguments(subject), root.withArguments(subject).negate), family.bart, family.lisa, family.homer, family.marge), "the non-roots are everyone with a parent");

	// As a schedule: one settling a base relation fed by a derived one.
	// Each root adopts a fresh child until no person is a root.
	static struct Adopt {
		size_t root;
		bool opCall(ref ecrs.context.Context context) @nogc nothrow @trusted {
			const(ecrs.context.Context)* view = &context;
			ecrs.registry.EntityId orphan = ecrs.registry.invalidEntity;
			foreach (entity; ecrs.context.entities(*view))
				if ((*view).hasComponent(entity, root) && (*view).hasComponent!Person(entity)) {
					orphan = entity;
					break;
				}
			if (orphan == ecrs.registry.invalidEntity) return true;
			immutable adopter = ecrs.context.addEntity(context);
			return adopter != ecrs.registry.invalidEntity && ecrs.context.ensureComponent!Parent(context, orphan).related.pushBack(adopter);
		}
	}
	immutable size_t[1] watched = [parent];
	auto settle = ecrs.schedules.untilStable(ecrs.schedules.sequential(evaluation(program), Adopt(root)), watched[]);
	assert(settle(family.context), "the settling schedule succeeded");
	assert(program.lastStatus == ecrs.datalog.program.Status.ok, "the settling schedule's evaluations succeeded");
	assert(count(program, family.context, root.withArguments(subject), person.withArguments(subject)) == 0, "no person is a root once settled");
	assert(sameSet(solutions(program, family.context, 0, parent.withArguments(ecrs.relation.Term(family.abraham), subject)), family.jackie + 1), "Abraham adopted the first fresh child");
	assert(sameSet(solutions(program, family.context, 0, parent.withArguments(ecrs.relation.Term(family.jackie), subject)), family.jackie + 2), "Jackie adopted the second fresh child");

	// A stratum reruns only when what its rules read changes: a new person reruns `root`'s alone; a new parent reruns `hasParent`'s, then `root`'s.
	immutable hasParentAt = family.context.generation(hasParent), rootAt = family.context.generation(root);
	immutable maggie = ecrs.context.addEntity(family.context);
	assert(maggie != ecrs.registry.invalidEntity, "addEntity gave a live id");
	assert(ecrs.context.addComponent!Person(family.context, maggie) !is null, "Maggie is a person");
	assert(sameSet(solutions(program, family.context, 0, root.withArguments(subject), person.withArguments(subject)), maggie), "a new person without parents is the only root");
	assert(family.context.generation(hasParent) == hasParentAt, "a new person does not rerun hasParent's stratum");
	assert(family.context.generation(root) > rootAt, "a new person reruns root's stratum");

	assert(ecrs.context.ensureComponent!Parent(family.context, maggie).related.pushBack(family.homer), "appended related entity to relation component");
	assert(count(program, family.context, root.withArguments(subject), person.withArguments(subject)) == 0, "a new parent removes the last root");
	assert(family.context.generation(hasParent) > hasParentAt, "storage generation advanced after mutation");
}

@system unittest {
	// Recursion on both sides over a 40-node chain needs the derived relation's own index, extended each round; plus fixed-arity and 3-ary relations, and empty slots.
	alias Edge = ecrs.relation.Relation!1;
	alias Labelled = ecrs.relation.Relation!2;

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);

	enum nodeCount = 40;
	ecrs.registry.EntityId[nodeCount] nodes;
	foreach (i; 0 .. nodeCount) nodes[i] = ecrs.context.addEntity(context);
	foreach (i; 0 .. nodeCount) ecrs.context.addComponent!Edge(context, nodes[i]).related[0] = i + 1 < nodeCount ? nodes[i + 1] : ecrs.registry.invalidEntity;
	ecrs.registry.EntityId label = ecrs.context.addEntity(context);
	auto labels = ecrs.context.addComponent!Labelled(context, nodes[0]);
	labels.related[0] = nodes[5];
	labels.related[1] = label;

	immutable edge = ecrs.registry.componentId!Edge();
	immutable labelled = ecrs.registry.componentId!Labelled();
	immutable path = program.derived("test.datalog.path", 1);
	immutable tagged = program.derived("test.datalog.tagged", 2);
	mixin(ecrs.datalog.program.createVariables!("subject", "relative", "other", "mark"));
	assert(program.addRule(path.withArguments(subject, relative), edge.withArguments(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.addRule(path.withArguments(subject, other), path.withArguments(subject, relative), path.withArguments(relative, other)) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.addRule(tagged.withArguments(subject, other, mark), labelled.withArguments(subject, relative, mark), path.withArguments(relative, other)) == ecrs.datalog.program.Status.ok, "datalog rule added");

	assert(count(program, context, path.withArguments(subject, relative)) == nodeCount * (nodeCount - 1) / 2, "a chain's closure holds every forward pair");
	assert(count(program, context, tagged.withArguments(ecrs.relation.Term(nodes[0]), other, ecrs.relation.Term(label))) == nodeCount - 6, "a ternary rule carries the label along the path");

	size_t seen = 0;
	ecrs.datalog.program.Atom[1] all = [path.withArguments(subject, relative)];
	assert(query(program, context, all[], (bindings) { return ++seen < 3; }) == ecrs.datalog.program.Status.ok, "datalog query succeeded"); // stops early
	assert(seen == 3, "a query stops at the first false from its callback");
}

@system unittest {
	// Transitive and reflexive traits on a base relation, read as closures from either end, with both ends unbound, and under negation.
	static import fp.testing;
	alias IsA = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	enum unique = 7;
	immutable isA = ecrs.registry.componentId!(IsA, unique)();
	ecrs.registry.setRelationTraits(isA, ecrs.registry.RelationTrait.transitive);
	scope(exit) ecrs.registry.setRelationTraits(isA, 0);

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);

	ecrs.registry.EntityId animal = ecrs.context.addEntity(context), mammal = ecrs.context.addEntity(context), cat = ecrs.context.addEntity(context),
		dog = ecrs.context.addEntity(context), rock = ecrs.context.addEntity(context);
	assert(ecrs.context.addComponent!(IsA, unique)(context, mammal).related.pushBack(animal), "dynamic relation added with one entity");
	assert(ecrs.context.addComponent!(IsA, unique)(context, cat).related.pushBack(mammal), "dynamic relation added with one entity");
	assert(ecrs.context.addComponent!(IsA, unique)(context, dog).related.pushBack(mammal), "dynamic relation added with one entity");
	ecrs.registry.EntityId[5] everything = [animal, mammal, cat, dog, rock];
	foreach (entity; everything) assert(ecrs.context.addComponent!Person(context, entity) !is null, "component was added");

	immutable person = ecrs.registry.componentId!Person();
	mixin(ecrs.datalog.program.createVariables!("subject", "relative"));
	assert(sameSet(solutions(program, context, 1, isA.withArguments(ecrs.relation.Term(cat), relative)), mammal, animal), "a transitive relation reads as its closure from a bound owner");
	assert(sameSet(solutions(program, context, 0, isA.withArguments(subject, ecrs.relation.Term(animal))), mammal, cat, dog), "a transitive relation reads as its closure from a bound target");
	assert(sameSet(solutions(program, context, 0, isA.withArguments(subject, relative)), mammal, cat, dog), "with both ends unbound every owner appears"); // every owner
	assert(sameSet(solutions(program, context, 0, person.withArguments(subject), isA.withArguments(subject, ecrs.relation.Term(animal)).negate), animal, rock), "negating a closure keeps the entities outside it");

	// Reflexive relates each entity in the field to itself, and only those: rock never occurs.
	ecrs.registry.setRelationTraits(isA, ecrs.registry.RelationTrait.transitive | ecrs.registry.RelationTrait.reflexive);
	assert(sameSet(solutions(program, context, 1, isA.withArguments(ecrs.relation.Term(cat), relative)), cat, mammal, animal), "a reflexive closure includes the owner itself");
	assert(sameSet(solutions(program, context, 0, isA.withArguments(subject, subject)), animal, mammal, cat, dog), "reflexive pairs cover the field only");
	assert(sameSet(solutions(program, context, 1, isA.withArguments(ecrs.relation.Term(rock), relative))), "an entity outside the field has no reflexive pair");

	// A refused allocation fails a closure read from either end or neither, on a fresh program so nothing is cached; enough allocations find every pair.
	ecrs.registry.setRelationTraits(isA, ecrs.registry.RelationTrait.transitive | ecrs.registry.RelationTrait.reflexive | ecrs.registry.RelationTrait.symmetric);
	ecrs.datalog.program.Atom[1][4] reads = [[isA.withArguments(ecrs.relation.Term(cat), relative)], [isA.withArguments(subject, ecrs.relation.Term(animal))], [isA.withArguments(subject, relative)], [isA.withArguments(subject, subject)]];
	foreach (ref read; reads) {
		size_t expected = 0;
		{
			ecrs.datalog.program.Program fresh;
			scope(exit) ecrs.datalog.program.free(fresh);
			assert(query(fresh, context, read[], (bindings) { ++expected; return true; }) == ecrs.datalog.program.Status.ok, "datalog query succeeded");
		}
		for (size_t allowed = 0;; ++allowed) {
			ecrs.datalog.program.Program fresh;
			scope(exit) ecrs.datalog.program.free(fresh);
			size_t found = 0;
			auto previous = fp.testing.limitAllocations(allowed);
			immutable failure = query(fresh, context, read[], (bindings) { ++found; return true; });
			fp.testing.restoreAllocator(previous);
			if (failure == ecrs.datalog.program.Status.ok) {
				assert(found == expected, "a read within budget finds every pair");
				break;
			}
			assert(failure == ecrs.datalog.program.Status.outOfMemory, "allocation refusal reported outOfMemory");
		}
	}
}

@system unittest {
	// Symmetric: one stored edge answers both ways, and a derived relation over it is re-evaluated when the traits change.
	alias Sibling = ecrs.relation.Relation!1;
	immutable sibling = ecrs.registry.componentId!Sibling();

	auto family = makeFamily();
	scope(exit) ecrs.context.free(family.context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);
	ecrs.context.addComponent!Sibling(family.context, family.bart).related[0] = family.lisa;

	immutable hasSibling = program.derived("test.datalog.hasSibling", 0);
	mixin(ecrs.datalog.program.createVariables!("subject", "relative"));
	assert(program.addRule(hasSibling.withArguments(subject), sibling.withArguments(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(sameSet(solutions(program, family.context, 0, hasSibling.withArguments(subject)), family.bart), "without symmetry only Bart has a sibling");

	ecrs.registry.setRelationTraits(sibling, ecrs.registry.RelationTrait.symmetric);
	scope(exit) ecrs.registry.setRelationTraits(sibling, 0);
	assert(sameSet(solutions(program, family.context, 0, hasSibling.withArguments(subject)), family.bart, family.lisa), "a symmetric relation reads both ways");
	assert(sameSet(solutions(program, family.context, 1, sibling.withArguments(ecrs.relation.Term(family.lisa), relative)), family.bart), "a symmetric relation reads back from the target");
}

@system unittest {
	// A transitive derived relation read in its own stratum: 0->4 needs the closure fact 0->3, pairing new 0->2 with old 2->3, which no delta holds.
	alias Edge = ecrs.relation.Relation!1;
	alias Bridge = ecrs.relation.Relation!(1, ecrs.relation.Holds.entities);
	enum bridgeUnique = 3;
	static struct Start {}

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	ecrs.datalog.program.Program program;
	scope(exit) ecrs.datalog.program.free(program);

	ecrs.registry.EntityId[6] nodes;
	foreach (ref entity; nodes) entity = ecrs.context.addEntity(context);
	ecrs.context.addComponent!Edge(context, nodes[0]).related[0] = nodes[1];
	ecrs.context.addComponent!Edge(context, nodes[2]).related[0] = nodes[3];
	ecrs.context.addComponent!Edge(context, nodes[4]).related[0] = nodes[5];
	ecrs.context.addComponent!(Bridge, bridgeUnique)(context, nodes[1]).related[0] = nodes[2];
	ecrs.context.addComponent!(Bridge, bridgeUnique)(context, nodes[3]).related[0] = nodes[4];
	assert(ecrs.context.addComponent!Start(context, nodes[0]) !is null, "component was added");

	immutable start = ecrs.registry.componentId!Start();
	immutable edge = ecrs.registry.componentId!Edge();
	immutable bridge = ecrs.registry.componentId!(Bridge, bridgeUnique)();
	immutable conn = program.derived("test.datalog.conn", 1);
	ecrs.registry.setRelationTraits(conn, ecrs.registry.RelationTrait.transitive);
	mixin(ecrs.datalog.program.createVariables!("subject", "relative", "other"));
	assert(program.addRule(conn.withArguments(subject, relative), edge.withArguments(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
	assert(program.addRule(conn.withArguments(subject, other), start.withArguments(subject), conn.withArguments(subject, relative), bridge.withArguments(relative, other)) == ecrs.datalog.program.Status.ok, "datalog rule added");

	assert(sameSet(solutions(program, context, 1, conn.withArguments(ecrs.relation.Term(nodes[0]), relative)), nodes[1], nodes[2], nodes[3], nodes[4], nodes[5]), "a recursive rule crosses each bridge from the start");
}

@system unittest {
	// Parallel evaluation derives exactly what serial evaluation does: reach over a pseudo-random graph with cycles, and a negated stratum, on pools of 1 and 4.
	alias Edge = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	enum unique = 11;
	immutable edge = ecrs.registry.componentId!(Edge, unique)();
	immutable person = ecrs.registry.componentId!Person();

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	enum nodeCount = 400; // wide enough that rounds pass `parallelThreshold`
	ecrs.registry.EntityId[nodeCount] nodes;
	foreach (ref entity; nodes) {
		entity = ecrs.context.addEntity(context);
		assert(ecrs.context.addComponent!Person(context, entity) !is null, "component was added");
	}
	auto random = fp.algorithms.createRandom(12_345);
	foreach (i; 0 .. 2 * nodeCount) {
		immutable from = fp.algorithms.randomBelow(random, nodeCount), to = fp.algorithms.randomBelow(random, nodeCount);
		assert(ecrs.context.ensureComponent!(Edge, unique)(context, nodes[from]).related.pushBack(nodes[to]), "appended related entity to relation component");
	}

	fp.dynarray.DynamicArray!ulong[3] results;
	size_t[3] isolated;
	immutable size_t[3] poolSizes = [0, 1, 4];
	foreach (run, workers; poolSizes) {
		auto pool = workers == 0 ? null : bc.threadpool.create(workers);
		scope(exit) if (pool !is null) bc.threadpool.free(pool);
		ecrs.datalog.program.Program program;
		scope(exit) ecrs.datalog.program.free(program);

		mixin(ecrs.datalog.program.createVariables!("subject", "relative", "other"));
		immutable reach = program.derived("test.datalog.parallelReach", 1);
		immutable cyclic = program.derived("test.datalog.parallelCyclic", 0);
		immutable acyclic = program.derived("test.datalog.parallelAcyclic", 0);
		assert(program.addRule(reach.withArguments(subject, relative), edge.withArguments(subject, relative)) == ecrs.datalog.program.Status.ok, "datalog rule added");
		assert(program.addRule(reach.withArguments(subject, other), reach.withArguments(subject, relative), edge.withArguments(relative, other)) == ecrs.datalog.program.Status.ok, "datalog rule added");
		assert(program.addRule(cyclic.withArguments(subject), reach.withArguments(subject, subject)) == ecrs.datalog.program.Status.ok, "datalog rule added");
		assert(program.addRule(acyclic.withArguments(subject), person.withArguments(subject), cyclic.withArguments(subject).negate) == ecrs.datalog.program.Status.ok, "datalog rule added");
		assert(program.evaluate(context, pool) == ecrs.datalog.program.Status.ok, "datalog program evaluated cleanly");
		assert(!context.inParallel, "context is no longer in parallel section");

		results[run] = dump(program, context, reach, pool);
		ecrs.datalog.program.Atom[1] acyclicQuery = [acyclic.withArguments(subject)];
		assert(query(program, context, acyclicQuery[], (bindings) { ++isolated[run]; return true; }, pool) == ecrs.datalog.program.Status.ok, "datalog query succeeded");
	}
	scope(exit) foreach (ref result; results) fp.dynarray.free(result);

	assert(results[0].size > nodeCount, "the random graph's closure is not trivial");
	assert(results[1].slice == results[0].slice, "a one-worker pool derives what serial evaluation does");
	assert(results[2].slice == results[0].slice, "a four-worker pool derives what serial evaluation does");
	assert(isolated[0] > 0, "some nodes are acyclic");
	assert(isolated[0] < nodeCount, "some nodes are on a cycle");
	assert(isolated[1] == isolated[0], "a one-worker pool finds the same acyclic nodes");
	assert(isolated[2] == isolated[0], "a four-worker pool finds the same acyclic nodes");
}
