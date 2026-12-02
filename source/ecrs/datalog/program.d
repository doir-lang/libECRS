/// Datalog program definitions, atoms, rules, and lifecycle operations.
module ecrs.datalog.program;

static import bc.monitor;
static import ecrs.context;
static import ecrs.registry;
public import ecrs.registry : ComponentId, EntityId, invalidEntity;
static import ecrs.relation;
static import ecrs.schedules;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : back, clear, concatenate, pushBack, size, slice;
static import fp.pointer;
static import std.typecons;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Maximum number of arguments in a single atom, including the owning entity.
enum size_t maxArity = 8;

/// Result code returned by `Program` operations.
///
/// Examples:
/// ---
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// Program program;
/// scope(exit) free(program);
/// immutable parent = ecrs.registry.componentId!Parent();
/// immutable ancestor = program.derived("example.status.ancestor", 1);
/// mixin(createVariables!("subject", "relative", "other"));
/// assert(program.addRule(ancestor.withArguments(subject, relative), parent.withArguments(subject, relative)) == Status.ok);
/// assert(program.addRule(ancestor.withArguments(subject, other), parent.withArguments(subject, relative)) == Status.invalid);
/// ---
enum Status {
	ok, /// The operation succeeded.
	invalid, /// A rule or query was invalid (wrong arity, non-derived rule head, or an unbound variable).
	unstratifiable, /// The rules contain a cycle through negation and cannot be evaluated.
	outOfMemory, /// Memory allocation failed.
}

/// A single predicate in a rule or query, representing `relation(arguments...)` or its negation.
/// The first argument is always the owning entity, followed by any relation columns.
/// Build atoms with `withArguments` and negate them with `negate`.
///
/// Examples:
/// ---
/// import ecrs.relation : asTerm;
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// immutable parent = ecrs.registry.componentId!Parent();
/// mixin(createVariables!("child"));
/// immutable EntityId parentEntity = 2;
/// Atom atom = parent.withArguments(child, parentEntity.asTerm);
/// assert(atom.relation == parent);
/// assert(atom.arity == 2);
/// assert(!atom.negated);
/// ---
struct Atom {
	ComponentId relation = fp.pointer.notFound; /// The relation's component id.
	uint arity = 0; /// How many of `arguments` are used.
	bool negated = false; /// Whether the atom holds when the tuple is absent.
	ecrs.relation.Term[maxArity] arguments; /// The arguments: variables or constants.
}

/// Callback invoked for each match produced by `query`.
/// `bindings` holds the matched entity id for each variable, indexed by variable id; return `true` to continue searching or `false` to stop early.
alias Emit = bool delegate(const(EntityId)[] bindings) @nogc nothrow;

/// A Datalog program holding derived relation declarations, rules, and internal evaluation caches.
/// Call `free` when done to release its memory.
/// While attached to a context via `attach`, the `Program` must stay at the same memory address.
///
/// Examples:
/// ---
/// static struct Edge { mixin ecrs.relation.Relates!1; }
/// Program program;
/// scope(exit) free(program);
/// immutable edge = ecrs.registry.componentId!Edge();
/// immutable reaches = program.derived("example.program.reaches", 1);
/// mixin(createVariables!("subject", "relative"));
/// assert(program.addRule(reaches.withArguments(subject, relative), edge.withArguments(subject, relative)) == Status.ok);
/// assert(program.validateInvariants);
/// assert(program.lastStatus == Status.ok);
/// ---
struct Program {
	/// Rules added to the program.
	fp.dynarray.DynamicArray!Rule rules;
	/// Component ids of derived relations defined by `derived`.
	fp.dynarray.DynamicArray!ComponentId derivedRelations;
	/// Stratification order, dependencies first, current while `stratified`.
	fp.dynarray.DynamicArray!Stratum strata;
	/// Lazily built relation indexes shared across parallel joins.
	bc.monitor.Monitor!(fp.dynarray.DynamicArray!Index) indexes;
	/// Registry `traitsGeneration` when strata last forgot their runs.
	size_t traitsSeen = 0;
	/// Whether `strata` reflects the current `rules`.
	bool stratified = false;
	/// Status returned by the last `evaluate` call.
	Status status = Status.ok;
	/// Address where `attach` registered this program, or null.
	const(Program)* attachedAt = null;
}


// --- terms and atoms ---------------------------------------------------------

/// Creates a query variable with the given zero-based `id`.
/// Variables within a single rule or query are numbered starting from 0; prefer `createVariables` to declare several at once.
///
/// Params:
///   id = Zero-based variable identifier within a rule or query.
///
/// Returns: Variable `Term` representing `id`.
///
/// Examples:
/// ---
/// auto first = variable(0);
/// assert(first.isVariable);
/// assert(first.variableId == 0);
/// ---
ecrs.relation.Term variable(size_t id) {
	assert(id < ecrs.relation.VariableId.max, "variable id would wrap when counted");

	ecrs.relation.Term term;
	term.isVariable = true;
	term.variableId = cast(ecrs.relation.VariableId) id;

	assert(term.isVariable, "term is not marked as a variable");
	assert(term.variableId == id, "variable lost its id");
	return term;
}

/// Generates local variable declarations for use with `mixin`, numbered `0, 1, ...` in order.
/// Use this to name a rule's variables cleanly instead of calling `variable(0)`, `variable(1)`, and so on by hand.
///
/// Params:
///   names = Variable names to declare.
///
/// Examples:
/// ---
/// mixin(createVariables!("subject", "relative"));
/// assert(subject.variableId == 0);
/// assert(relative.variableId == 1);
/// ---
template createVariables(names...) {
	static assert(names.length > 0, "createVariables needs at least one name");
	enum string createVariables = "auto " ~ variableDeclarations!(0, names) ~ ";";
}

/// Builds a positive `Atom` matching `relation(arguments...)`.
/// Pass variables (from `createVariables` or `variable`) and constants (from `ecrs.relation.asTerm`), with the owning entity first.
/// Designed to read naturally with UFCS, as in `parent.withArguments(subject, relative)`.
///
/// Params:
///   relation = Component id of the relation predicate.
///   arguments = Term arguments to the atom, owning entity first.
///
/// Returns: Positive `Atom` binding `relation` to `arguments`.
///
/// Examples:
/// ---
/// static struct Edge { mixin ecrs.relation.Relates!1; }
/// immutable edge = ecrs.registry.componentId!Edge();
/// mixin(createVariables!("from", "to"));
/// auto atom = edge.withArguments(from, to);
/// assert(atom.relation == edge);
/// assert(atom.arity == 2);
/// assert(!atom.negated);
/// ---
Atom withArguments(ComponentId relation, const(ecrs.relation.Term)[] arguments...) {
	assert(arguments.length >= 1, "atom has no arguments");
	assert(arguments.length <= maxArity, "atom exceeds maxArity");
	assert(relation != fp.pointer.notFound, "atom of relation that was never made");

	Atom atom;
	atom.relation = relation;
	atom.arity = cast(uint) arguments.length;
	foreach (i, term; arguments) atom.arguments[i] = term;
	return atom;
}

/// Builds a positive `Atom` for component type `(T, unique)` without looking up its `ComponentId` first.
///
/// Params:
///   T = Relation component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// static struct Edge { mixin ecrs.relation.Relates!1; }
/// mixin(createVariables!("from", "to"));
/// auto atom = withArguments!Edge(from, to);
/// assert(atom.relation == ecrs.registry.componentId!Edge());
/// assert(atom.arity == 2);
/// assert(!atom.negated);
/// ---
template withArguments(T, size_t unique = 0) {
	Atom withArguments(const(ecrs.relation.Term)[] arguments...) {
		return .withArguments(ecrs.registry.componentId!(T, unique)(), arguments);
	}
}

/// Alias for `withArguments`.
alias atom = withArguments;

/// Returns a negated copy of `atom` that matches only when the tuple is absent from the store.
/// Designed to chain with UFCS, as in `blocked.withArguments(subject).negate`.
///
/// Params:
///   atom = Atom to negate.
///
/// Returns: Copy of `atom` with `negated` set to true.
///
/// Examples:
/// ---
/// static struct Blocked {}
/// immutable blocked = ecrs.registry.componentId!Blocked();
/// mixin(createVariables!("node"));
/// auto notBlocked = blocked.withArguments(node).negate;
/// assert(notBlocked.negated);
/// assert(notBlocked.relation == blocked);
/// ---
Atom negate(Atom atom) {
	assert(!atom.negated, "negating atom twice");
	assert(atom.arity >= 1, "atom has no arguments");
	assert(atom.arity <= maxArity, "atom exceeds maxArity");

	atom.negated = true;
	return atom;
}


// --- program lifecycle and rules ---------------------------------------------

/// Declares a new relation that `self` will compute and write into the store.
/// `columns` is the number of target entities per tuple after the owner: pass `0` for a tag (unary relation) or `1` or more for a multi-column dynamic relation.
/// Registers the underlying component under `name` on first use, or reuses it if it already exists with the same shape.
///
/// Returns the relation's `ComponentId`, or `fp.pointer.notFound` if `name` is already registered with a different shape or allocation fails (leaving `self` unchanged).
///
/// Params:
///   self = Program that will derive the relation.
///   name = Registry name for the derived relation component.
///   columns = Number of target entity columns after the owner (0 for a tag).
///
/// Returns: Component id of the derived relation, or `fp.pointer.notFound` on shape mismatch or out of memory.
///
/// Examples:
/// ---
/// Program program;
/// scope(exit) free(program);
/// immutable ancestor = program.derived("example.ancestor", 1);
/// assert(ancestor != fp.pointer.notFound);
/// assert(program.derived("example.ancestor", 1) == ancestor);
/// assert(program.derived("example.ancestor", 2) == fp.pointer.notFound);
/// ---
ComponentId derived(ref Program self, const(char)[] name, size_t columns) @trusted {
	assert(columns < maxArity, "relation wider than maxArity");
	assert(name.length > 0, "relation with no name");
	assert(validateInvariants(self), "program invariants violated before derived");

	immutable shape = columns == 0 ? ecrs.registry.RelationShape.init : ecrs.registry.RelationShape(cast(ushort) columns, true);

	ComponentId id = ecrs.registry.idOf(name);
	if (id == fp.pointer.notFound) {
		alias List = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
		auto hooks = columns == 0 ? ecrs.registry.Hooks.init : ecrs.registry.hooksFor!List();
		hooks.shape = shape;
		id = ecrs.registry.registerType(name, ecrs.registry.freshId(), columns == 0 ? 1 : List.sizeof, hooks);
		if (id == fp.pointer.notFound) return fp.pointer.notFound;
	} else {
		immutable existing = ecrs.registry.hooksOf(id).shape;
		if (existing.columns != shape.columns || existing.dynamic != shape.dynamic) return fp.pointer.notFound;
	}

	if (self.derivedRelations.contains(id)) return id;
	if (!self.derivedRelations.pushBack(id)) return fp.pointer.notFound;
	self.stratified = false;

	assert(ecrs.registry.hooksOf(id).shape.columns == columns, "relation registered with different shape");
	assert(validateInvariants(self), "program invariants violated after derived");
	return id;
}

/// Adds a rule `head :- body` to `self`.
/// Whenever every atom in `body` matches, the resulting `head` tuple is added to the derived relation.
///
/// Returns `Status.invalid` without modifying `self` if any atom has the wrong arity for its relation, `head` is negated or was not declared with `derived`, or any variable in `head` or a negated atom does not appear in at least one positive body atom.
/// Returns `Status.outOfMemory` if allocation fails.
///
/// Params:
///   self = Program to add the rule to.
///   head = Derived relation atom implied by `body`.
///   body = Body atoms that must all hold for `head` to be derived.
///
/// Returns: `Status.ok` on success, `Status.invalid` for malformed rules, or `Status.outOfMemory`.
///
/// Examples:
/// ---
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// Program program;
/// scope(exit) free(program);
/// immutable parent = ecrs.registry.componentId!Parent();
/// immutable ancestor = program.derived("example.addRule.ancestor", 1);
/// mixin(createVariables!("subject", "relative", "other"));
/// assert(program.addRule(ancestor.withArguments(subject, relative), parent.withArguments(subject, relative)) == Status.ok);
/// assert(program.addRule(ancestor.withArguments(subject, other), parent.withArguments(subject, relative), ancestor.withArguments(relative, other)) == Status.ok);
/// assert(program.addRule(ancestor.withArguments(subject, other), parent.withArguments(subject, relative)) == Status.invalid);
/// ---
Status addRule(ref Program self, Atom head, const(Atom)[] body...) @trusted {
	assert(validateInvariants(self), "program invariants violated before addRule");

	if (head.negated || !shapeMatches(head) || !self.derivedRelations.contains(head.relation)) return Status.invalid;
	const checked = validBody(body);
	if (checked.isNull) return Status.invalid;
	immutable variableCount = checked.get;
	foreach (term; head.arguments[0 .. head.arity])
		if (term.isVariable && !positivelyBound(body, term.variableId)) return Status.invalid;

	Rule rule;
	rule.head = head;
	rule.variableCount = variableCount;
	if (!rule.body.concatenate(body)) return Status.outOfMemory;
	immutable rules = self.rules.size;
	if (!self.rules.pushBack(rule))
		return Status.outOfMemory;
	self.stratified = false;

	assert(self.rules.size == rules + 1, "rule count did not grow by one");
	assert((*self.rules.back).body.size == body.length, "rule stored with wrong body");
	assert(validateInvariants(self), "program invariants violated after addRule");
	return Status.ok;
}

/// Attaches `self` to `context` so that entity renumbering (such as `swapEntities` or compaction) automatically updates any constant entity ids inside `self`'s rules.
/// `self` must not be moved in memory until `detach` is called.
///
/// Returns `false` if hook registration fails.
///
/// Params:
///   context = Entity-component context.
///   self = Program to attach (must stay at a stable address until `detach`).
///
/// Returns: True if attached, or false if hook registration failed.
///
/// Examples:
/// ---
/// import ecrs.relation : asTerm;
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// immutable first = ecrs.context.addEntity(context);
/// immutable second = ecrs.context.addEntity(context);
/// Program program;
/// scope(exit) free(program);
/// immutable parent = ecrs.registry.componentId!Parent();
/// immutable childOfSecond = program.derived("example.attach.childOfSecond", 0);
/// mixin(createVariables!("subject"));
/// assert(program.addRule(childOfSecond.withArguments(subject), parent.withArguments(subject, second.asTerm)) == Status.ok);
/// assert(context.attach(program));
/// assert(ecrs.context.swapEntities(context, first, second));
/// assert(program.rules[0].body[0].arguments[1].constant == first);
/// assert(context.detach(program));
/// ---
bool attach(ref ecrs.context.Context context, ref Program self) {
	assert(self.attachedAt is null || self.attachedAt is &self, "program moved since attached");
	assert(validateInvariants(self), "program invariants violated before attach");

	if (!ecrs.context.addRemapHook(context, &remapHook, &self)) return false;
	self.attachedAt = &self;

	assert(validateInvariants(self), "program invariants violated after attach");
	return true;
}

/// Detaches `self` from `context`, stopping automatic entity remapping.
/// Returns `false` if `self` was not attached to `context`.
///
/// Params:
///   context = Entity-component context.
///   self = Program to detach.
///
/// Returns: True if `self` was attached and removed, or false otherwise.
///
/// Examples:
/// ---
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// Program program;
/// assert(!detach(context, program));
/// ---
bool detach(ref ecrs.context.Context context, ref Program self) {
	assert(validateInvariants(self), "program invariants violated before detach");

	if (!ecrs.context.removeRemapHook(context, &remapHook, &self)) return false;
	self.attachedAt = null;

	assert(validateInvariants(self), "program invariants violated after detach");
	return true;
}

/// Updates all constant entity ids in `self`'s rules using `remap` (where `remap[oldId]` is the new id) and clears cached evaluation state so the next `evaluate` recomputes.
/// When a program is `attach`ed to a context, this is called automatically whenever entities are renumbered.
///
/// Params:
///   self = Program whose rule entity constants are remapped.
///   remap = Entity remapping slice.
///
/// Examples:
/// ---
/// import ecrs.relation : asTerm;
/// static struct Parent { mixin ecrs.relation.Relates!1; }
/// Program program;
/// scope(exit) free(program);
/// immutable parent = ecrs.registry.componentId!Parent();
/// immutable ofTwo = program.derived("example.remap.childOfTwo", 0);
/// mixin(createVariables!("subject"));
/// immutable EntityId two = 2;
/// assert(program.addRule(ofTwo.withArguments(subject), parent.withArguments(subject, two.asTerm)) == Status.ok);
/// immutable EntityId[3] remap = [0, 2, 1];
/// program.remapEntities(remap[]);
/// assert(program.rules[0].body[0].arguments[1].constant == 1);
/// ---
void remapEntities(ref Program self, const(EntityId)[] remap) @trusted {
	assert(remap.length == 0 || remap[invalidEntity] == invalidEntity, "renumbering moves invalid entity");
	assert(validateInvariants(self), "program invariants violated before remapEntities");

	void fix(ref Atom atom) {
		foreach (ref term; atom.arguments[0 .. atom.arity])
			if (!term.isVariable && term.constant < remap.length) term.constant = remap[term.constant];
	}
	foreach (ref rule; self.rules.slice) {
		fix(rule.head);
		foreach (ref atom; rule.body.slice) fix(atom);
	}
	// Derived lists are sorted by id, so renumbering invalidates their order.
	self.dropIndexes();
	self.forgetRuns();

	assert(bc.monitor.read(self.indexes).value.size == 0, "indexes kept across renumbering");
	assert(validateInvariants(self), "program invariants violated after remapEntities");
}

/// Returns the `Status` from the most recent `evaluate` call on `self` (whether called directly, through `query`, or via an `Evaluation` schedule), or `Status.ok` if `self` has never been evaluated.
///
/// Params:
///   self = Program to query.
///
/// Returns: `Status` from the most recent evaluation, or `Status.ok` if never run.
///
/// Examples:
/// ---
/// Program program;
/// scope(exit) free(program);
/// assert(program.lastStatus == Status.ok);
/// ---
Status lastStatus(const ref Program self) {
	assert(validateInvariants(self), "program invariants violated");

	return self.status;
}


/// Checks that `self`'s internal state is consistent: derived relations are unique, all rules and atoms are well-formed, strata cover every derived relation once when stratified, cached indexes are sorted, and the program has not moved while attached.
///
/// Params:
///   self = Program to validate.
///
/// Returns: True if all rule, stratification, index, and attachment invariants hold.
///
/// Examples:
/// ---
/// static struct Edge { mixin ecrs.relation.Relates!1; }
/// Program program;
/// scope(exit) free(program);
/// immutable edge = ecrs.registry.componentId!Edge();
/// immutable reaches = program.derived("example.validate.reaches", 1);
/// mixin(createVariables!("subject", "relative"));
/// assert(program.addRule(reaches.withArguments(subject, relative), edge.withArguments(subject, relative)) == Status.ok);
/// assert(program.validateInvariants);
/// ---
bool validateInvariants(ref const Program self) @trusted {
	bool ok = (self.attachedAt is null || self.attachedAt is &self)
		&& fp.dynarray.validateInvariants(self.rules)
		&& fp.dynarray.validateInvariants(self.derivedRelations)
		&& fp.dynarray.validateInvariants(self.strata);
	foreach (i; 0 .. self.derivedRelations.size) {
		immutable id = self.derivedRelations[i];
		ok = ok && id != fp.pointer.notFound;
		foreach (earlier; 0 .. i)
			ok = ok && self.derivedRelations[earlier] != id;
	}
	foreach (ref rule; self.rules.slice)
		ok = ok && validateRule(self, rule);
	if (self.stratified)
		ok = ok && validateStrata(self);
	ok = ok && validateIndexes(self);
	return ok;
}

/// Releases all memory owned by `self` and resets it to `Program.init`.
/// Any derived facts already written to the store remain untouched.
/// Call `detach` before freeing an attached program.
///
/// Params:
///   self = Program to free.
///
/// Examples:
/// ---
/// Program program;
/// assert(program.derived("example.free", 0) != fp.pointer.notFound);
/// free(program);
/// assert(program.derivedRelations.isNull);
/// assert(program.rules.isNull);
/// ---
void free(ref Program self) @trusted {
	assert(self.attachedAt is null, "freeing attached program; detach it first");
	assert(validateInvariants(self), "program invariants violated before free");

	fp.dynarray.free(self.rules);
	fp.dynarray.free(self.derivedRelations);
	self.dropStrata();
	fp.dynarray.free(self.strata);
	self.dropIndexes();
	fp.dynarray.free(bc.monitor.write(self.indexes).value);
	self = Program.init;

	assert(self.rules.isNull, "rules left holding memory");
	assert(self.derivedRelations.isNull, "derived left holding memory");
	assert(self.strata.isNull, "strata left holding memory");
	assert(validateInvariants(self), "freed program violates invariants");
}


// --- package helpers ---------------------------------------------------------

/// One Datalog rule `head :- body`.
package(ecrs.datalog) struct Rule {
	Atom head; /// The atom the rule derives.
	fp.dynarray.DynamicArray!Atom body; /// The atoms that must all hold, positive ones first in join order.
	size_t variableCount; /// How many variables the rule numbers.
}

/// One sorted, unique `(key, owner)` index entry.
/// The owner's tuples are rescanned for the rest, so inserting into a derived list never invalidates an entry.
package(ecrs.datalog) struct IndexEntry {
	EntityId key; /// The value in the indexed column.
	EntityId owner; /// The owner of a tuple holding `key`.
}

/// Cached column index for a single `(relation, column)` pair at a given storage generation.
package(ecrs.datalog) struct Index {
	ComponentId relation; /// The indexed relation.
	size_t column; /// The indexed column, 1 or more.
	size_t generation; /// The relation's storage generation the entries were built at.
	fp.dynarray.DynamicArray!IndexEntry entries; /// The sorted, unique entries.
}

/// Derived relations evaluated together, and every relation their rules mention, themselves included: what `whenChanged` watches to rerun it.
package(ecrs.datalog) struct Stratum {
	fp.dynarray.DynamicArray!size_t members; /// Indexes into `Program.derivedRelations`.
	fp.dynarray.DynamicArray!ComponentId inputs; /// Every relation the members' rules mention.
	size_t seen = ecrs.schedules.neverRan; /// The context generation `whenChanged` last ran the stratum at.
}

/// Variable count wrapper returned by `validBody`.
package(ecrs.datalog) struct VariableCount {
	size_t value; /// The number of variables the body binds.
	alias value this;
}

/// Whether `list` contains `value`.
package(ecrs.datalog) bool contains(const fp.dynarray.DynamicArray!ComponentId list, ComponentId value) @trusted {
	assert(value != fp.pointer.notFound, "looking up relation that was never made");

	return fp.algorithms.contains(list.slice, value);
}

/// The index of `relation` in `self.derivedRelations`, or `fp.pointer.notFound`.
package(ecrs.datalog) size_t derivedIndex(const ref Program self, ComponentId relation) @trusted {
	assert(self.derivedRelations.size < fp.pointer.allocationRefused, "index could read as sentinel");

	return fp.algorithms.find(self.derivedRelations.slice, relation);
}

/// Clears all cached column indexes on `self`.
package(ecrs.datalog) void dropIndexes(ref Program self) @trusted {
	auto indexes = bc.monitor.write(self.indexes);
	indexes.value.clear();
}

/// Clears all computed strata on `self` and marks it unstratified.
package(ecrs.datalog) void dropStrata(ref Program self) @trusted {
	self.strata.clear();
	self.stratified = false;

	assert(self.strata.size == 0, "strata left after dropping");
}

/// Makes every stratum rerun on the next evaluate, as when rule constants or traits change what the same inputs derive.
package(ecrs.datalog) void forgetRuns(ref Program self) @trusted {
	foreach (ref stratum; self.strata.slice) stratum.seen = ecrs.schedules.neverRan;
}

/// Checks arities and safety, every variable of a negated atom appearing in a positive one, and counts the variables.
package(ecrs.datalog) std.typecons.Nullable!VariableCount validBody(const(Atom)[] body) {
	size_t variableCount;
	foreach (ref atom; body) {
		if (!shapeMatches(atom)) return typeof(return).init;
		foreach (term; atom.arguments[0 .. atom.arity]) {
			if (!term.isVariable) continue;
			if (term.variableId >= maxVariables) return typeof(return).init;
			if (term.variableId + 1 > variableCount) variableCount = term.variableId + 1;
		}
	}
	foreach (ref atom; body) {
		if (!atom.negated) continue;
		foreach (term; atom.arguments[0 .. atom.arity])
			if (term.isVariable && !positivelyBound(body, term.variableId)) return typeof(return).init;
	}

	foreach (ref atom; body) {
		foreach (term; atom.arguments[0 .. atom.arity]) assert(!term.isVariable || term.variableId < variableCount, "variable past count");
	}
	return typeof(return)(VariableCount(variableCount));
}


// --- helpers -----------------------------------------------------------------

private enum size_t maxVariables = 256;

private template variableDeclarations(int id, names...) {
	static if (names.length == 0) enum string variableDeclarations = "";
	else enum string variableDeclarations = (id ? ", " : "") ~ names[0] ~ " = ecrs.datalog.variable(" ~ id.stringof ~ ")" ~ variableDeclarations!(id + 1, names[1 .. $]);
}

private bool shapeMatches(const ref Atom atom) {
	assert(atom.arity <= maxArity, "atom past maxArity");

	return atom.relation != fp.pointer.notFound && atom.arity == 1 + ecrs.registry.hooksOf(atom.relation).shape.columns;
}

private bool positivelyBound(const(Atom)[] body, size_t variable) {
	assert(variable < size_t.max, "variable id past any rule");

	foreach (ref atom; body)
		if (!atom.negated)
			foreach (term; atom.arguments[0 .. atom.arity])
				if (term.isVariable && term.variableId == variable) return true;
	return false;
}

private bool validateAtom(ref const Atom atom, size_t variableCount) {
	bool ok = atom.relation != fp.pointer.notFound && atom.arity >= 1 && atom.arity <= maxArity;
	foreach (i; 0 .. atom.arity)
		if (atom.arguments[i].isVariable) ok = ok && atom.arguments[i].variableId < variableCount;
	return ok;
}

private bool validateRule(ref const Program self, ref const Rule rule) @trusted {
	bool ok = !rule.head.negated
		&& self.derivedRelations.contains(rule.head.relation)
		&& validateAtom(rule.head, rule.variableCount)
		&& fp.dynarray.validateInvariants(rule.body);
	foreach (ref atom; rule.body.slice)
		ok = ok && validateAtom(atom, rule.variableCount);
	return ok;
}

private bool validateStrata(ref const Program self) @trusted {
	bool ok = true;
	size_t covered = 0;
	foreach (ref stratum; self.strata.slice) {
		ok = ok && fp.dynarray.validateInvariants(stratum.members)
			&& fp.dynarray.validateInvariants(stratum.inputs);
		foreach (member; stratum.members.slice)
			ok = ok && member < self.derivedRelations.size;
		foreach (id; stratum.inputs.slice)
			ok = ok && id != fp.pointer.notFound;
		covered += stratum.members.size;
	}
	ok = ok && covered == self.derivedRelations.size;
	foreach (derivedIndex; 0 .. self.derivedRelations.size) {
		size_t hits = 0;
		foreach (ref stratum; self.strata.slice)
			foreach (member; stratum.members.slice)
				hits += member == derivedIndex;
		ok = ok && hits == 1;
	}
	return ok;
}

private bool validateIndexes(ref const Program self) @trusted {
	auto indexes = bc.monitor.read(*cast(bc.monitor.Monitor!(fp.dynarray.DynamicArray!Index)*) &self.indexes);
	bool ok = fp.dynarray.validateInvariants(indexes.value);
	foreach (ref index; indexes.value.slice) {
		ok = ok && index.relation != fp.pointer.notFound
			&& index.column >= 1 && index.column < maxArity
			&& fp.dynarray.validateInvariants(index.entries);
		foreach (i; 1 .. index.entries.size) {
			const previous = index.entries[i - 1], current = index.entries[i];
			ok = ok && (previous.key < current.key || (previous.key == current.key && previous.owner < current.owner));
		}
	}
	return ok;
}

// wrapper: adapts a call to the function-pointer type a hook slot requires
private void remapHook(void* program, const(EntityId)[] remap) {
	remapEntities(*cast(Program*) program, remap);
}
