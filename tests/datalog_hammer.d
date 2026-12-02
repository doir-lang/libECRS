/// Differential stress test for `ecrs.datalog`: random graphs and every rule shape the engine treats differently, each answer checked against a brute-force reference over adjacency matrices.
/// Each case then mutates the base relation and renumbers the store, and must still agree.
module datalog_hammer;


static import bc.threadpool;
static import ecrs.context;
static import ecrs.datalog;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.io;
static import fp.lifecycle;
static import fp.pointer;

@nogc nothrow:


// `restrict` leaves a row or column unrestricted when given this, which is never a node index.
private enum size_t anyNode = fp.pointer.notFound;

// Which path lengths `parity` keeps.
private enum Parity { odd, even }

// Whether `setEdge` adds or removes an edge.
private enum Presence { absent, present }

// A square boolean matrix, `size` rows by `size` columns.
private struct Matrix {
	size_t size;
	bool* cells;
	ref bool opIndex(size_t row, size_t column) @trusted @nogc nothrow { return cells[row * size + column]; }
}

private Matrix matrix(size_t size) @trusted {
	auto created = Matrix(size, cast(bool*) fp.pointer.allocator(null, size * size + 1));
	assert(created.cells !is null, "matrix cells allocated");
	fp.lifecycle.fill(created.cells[0 .. size * size + 1], false);
	return created;
}

private void release(ref Matrix released) @trusted {
	cast(void) fp.pointer.allocator(released.cells, 0);
	released.cells = null;
}

private bool equal(ref Matrix left, ref Matrix right) @trusted {
	return left.cells[0 .. left.size * left.size] == right.cells[0 .. right.size * right.size];
}

// Every pair joined by a path of one or more edges.
private Matrix transitive(ref Matrix adjacency) {
	immutable size = adjacency.size;
	auto closure = matrix(size);
	foreach (row; 0 .. size)
		foreach (column; 0 .. size)
			closure[row, column] = adjacency[row, column];
	foreach (via; 0 .. size)
		foreach (row; 0 .. size) {
			if (!closure[row, via]) continue;
			foreach (column; 0 .. size)
				if (closure[via, column]) closure[row, column] = true;
		}
	return closure;
}

// The reading of `adjacency` under `traits`, per `ecrs.registry.RelationTrait`'s definitions.
private Matrix withTraits(ref Matrix adjacency, uint traits) {
	immutable size = adjacency.size;
	immutable symmetric = (traits & ecrs.registry.RelationTrait.symmetric) != 0;
	immutable isTransitive = (traits & ecrs.registry.RelationTrait.transitive) != 0;
	auto base = matrix(size);
	scope(exit) release(base);
	foreach (row; 0 .. size)
		foreach (column; 0 .. size)
			base[row, column] = adjacency[row, column] || (symmetric && adjacency[column, row]);
	auto read = isTransitive ? transitive(base) : matrix(size);
	if (!isTransitive)
		foreach (row; 0 .. size)
			foreach (column; 0 .. size)
				read[row, column] = base[row, column];
	if (traits & ecrs.registry.RelationTrait.reflexive)
		foreach (row; 0 .. size) {
			bool inField = false;
			foreach (column; 0 .. size) inField |= adjacency[row, column] || adjacency[column, row];
			if (inField) read[row, row] = true;
		}
	return read;
}

// sameGeneration(subject, relative) :- edge(other, subject), edge(other, relative).
// sameGeneration(subject, relative) :- edge(subjectParent, subject), sameGeneration(subjectParent, relativeParent), edge(relativeParent, relative).
private Matrix sameGeneration(ref Matrix adjacency) {
	immutable size = adjacency.size;
	auto generations = matrix(size);
	foreach (parent; 0 .. size)
		foreach (row; 0 .. size) {
			if (!adjacency[parent, row]) continue;
			foreach (column; 0 .. size)
				if (adjacency[parent, column]) generations[row, column] = true;
		}
	for (bool changed = true; changed;) {
		changed = false;
		foreach (above; 0 .. size)
			foreach (aboveOther; 0 .. size) {
				if (!generations[above, aboveOther]) continue;
				foreach (row; 0 .. size) {
					if (!adjacency[above, row]) continue;
					foreach (column; 0 .. size)
						if (adjacency[aboveOther, column] && !generations[row, column]) generations[row, column] = changed = true;
				}
			}
	}
	return generations;
}

// Pairs joined by a path of odd, or with `Parity.even`, even nonzero, length.
private Matrix parity(ref Matrix adjacency, Parity kept) {
	immutable size = adjacency.size;
	auto oddPaths = matrix(size);
	auto evenPaths = matrix(size);
	foreach (row; 0 .. size)
		foreach (column; 0 .. size)
			oddPaths[row, column] = adjacency[row, column];
	for (bool changed = true; changed;) {
		changed = false;
		foreach (from; 0 .. size)
			foreach (via; 0 .. size)
				foreach (to; 0 .. size) {
					if (!adjacency[via, to]) continue;
					if (oddPaths[from, via] && !evenPaths[from, to]) evenPaths[from, to] = changed = true;
					if (evenPaths[from, via] && !oddPaths[from, to]) oddPaths[from, to] = changed = true;
				}
	}
	if (kept == Parity.even) {
		release(oddPaths);
		return evenPaths;
	}
	release(evenPaths);
	return oddPaths;
}


private alias Edge = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
private enum edgeUnique = 101, traitUnique = 102;
private struct Node {}

// One random graph held twice in the store: under `Edge`, which rules read plainly, and under the trait-bearing copy.
private struct Case {
	ecrs.context.Context context;
	size_t size;
	ecrs.registry.EntityId[64] nodes;
	Matrix adjacency;
	size_t* indexOf; // entity id -> node index, or fp.pointer.notFound
}

private void setEdge(ref Case testCase, size_t from, size_t to, Presence presence) @trusted {
	ecrs.registry.ComponentId[2] ids = [ecrs.registry.componentId!(Edge, edgeUnique)(), ecrs.registry.componentId!(Edge, traitUnique)()];
	foreach (id; ids) {
		auto list = &(cast(Edge*) ecrs.context.ensureComponent(testCase.context, testCase.nodes[from], id)).related;
		if (presence == Presence.present) {
			assert(fp.dynarray.pushBack(*list, testCase.nodes[to]), "edge appended");
			continue;
		}
		for (size_t position = fp.dynarray.size(*list); position-- > 0;)
			if ((*list)[position] == testCase.nodes[to]) cast(void) fp.dynarray.removeAt(*list, position);
	}
	testCase.adjacency[from, to] = presence == Presence.present;
}

private void rebuildIndex(ref Case testCase) @trusted {
	immutable slots = fp.dynarray.size(testCase.context.indexTable);
	testCase.indexOf = cast(size_t*) fp.pointer.allocator(testCase.indexOf, slots * size_t.sizeof);
	assert(testCase.indexOf !is null, "node index allocated");
	foreach (slot; 0 .. slots) testCase.indexOf[slot] = fp.pointer.notFound;
	foreach (i; 0 .. testCase.size) testCase.indexOf[testCase.nodes[i]] = i;
}

private Case makeCase(ref fp.algorithms.Random random) @trusted {
	Case testCase;
	testCase.context = ecrs.context.create();
	testCase.size = 2 + cast(uint) fp.algorithms.randomBelow(random, 38);
	testCase.adjacency = matrix(testCase.size);
	// Spare entities around the nodes, so ids and node indices differ.
	foreach (i; 0 .. testCase.size) {
		if (cast(uint) fp.algorithms.randomBelow(random, 4) == 0) {
			immutable spare = ecrs.context.addEntity(testCase.context);
			assert(spare != ecrs.registry.invalidEntity, "spare entity added");
		}
		testCase.nodes[i] = ecrs.context.addEntity(testCase.context);
		assert(ecrs.context.addComponent!Node(testCase.context, testCase.nodes[i]) !is null, "node component added");
	}
	immutable edges = cast(uint) fp.algorithms.randomBelow(random, 3 * testCase.size + 1);
	foreach (_; 0 .. edges) {
		immutable from = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
		immutable to = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
		setEdge(testCase, from, to, Presence.present); // duplicates and self-loops included
	}
	// Empty slots are not facts.
	auto firstEdges = &ecrs.context.ensureComponent!(Edge, edgeUnique)(testCase.context, testCase.nodes[0]).related;
	assert(fp.dynarray.pushBack(*firstEdges, ecrs.registry.invalidEntity), "empty slot appended");
	rebuildIndex(testCase);
	return testCase;
}

private void release(ref Case testCase) @trusted {
	release(testCase.adjacency);
	cast(void) fp.pointer.allocator(testCase.indexOf, 0);
	ecrs.context.free(testCase.context);
}

// The answers to `relation(owner, target)` as a matrix; an `invalidEntity` owner or target is left unbound.
private Matrix answers(ref ecrs.datalog.Program program, ref Case testCase, ecrs.registry.ComponentId relation, bc.threadpool.ThreadPool* pool, ecrs.registry.EntityId owner = ecrs.registry.invalidEntity, ecrs.registry.EntityId target = ecrs.registry.invalidEntity) @trusted {
	immutable ownerBound = owner != ecrs.registry.invalidEntity;
	immutable targetBound = target != ecrs.registry.invalidEntity;
	auto found = matrix(testCase.size);
	immutable ownerTerm = ownerBound ? ecrs.relation.Term(owner) : ecrs.datalog.variable(0);
	immutable targetTerm = targetBound ? ecrs.relation.Term(target) : ecrs.datalog.variable(1);
	ecrs.datalog.Atom[1] queried = [ecrs.datalog.atom(relation, ownerTerm, targetTerm)];
	immutable status = ecrs.datalog.query(program, testCase.context, queried[], (bindings) {
		immutable from = ownerBound ? owner : bindings[0];
		immutable to = targetBound ? target : bindings[1];
		assert(testCase.indexOf[from] != fp.pointer.notFound, "answer owner outside the graph");
		assert(testCase.indexOf[to] != fp.pointer.notFound, "answer target outside the graph");
		found[testCase.indexOf[from], testCase.indexOf[to]] = true;
		return true;
	}, pool);

	assert(status == ecrs.datalog.Status.ok, "datalog query succeeded");
	return found;
}

// `expected` restricted to row `onlyRow`, column `onlyColumn`, or both, as node indices.
private Matrix restrict(ref Matrix expected, size_t onlyRow, size_t onlyColumn) {
	auto restricted = matrix(expected.size);
	foreach (row; 0 .. restricted.size)
		foreach (column; 0 .. restricted.size)
			restricted[row, column] = expected[row, column] && (onlyRow == anyNode || row == onlyRow) && (onlyColumn == anyNode || column == onlyColumn);
	return restricted;
}

private struct Relations {
	ecrs.registry.ComponentId edge, edgeWithTraits, node;
	ecrs.registry.ComponentId left, right, doubly, sameGeneration, odd, even, unreached, viaTrait;
}

private Relations declare(ref ecrs.datalog.Program program, size_t root) {
	Relations relations;
	relations.edge = ecrs.registry.componentId!(Edge, edgeUnique)();
	relations.edgeWithTraits = ecrs.registry.componentId!(Edge, traitUnique)();
	relations.node = ecrs.registry.componentId!Node();
	relations.left = ecrs.datalog.derived(program, "hammer.left", 1);
	relations.right = ecrs.datalog.derived(program, "hammer.right", 1);
	relations.doubly = ecrs.datalog.derived(program, "hammer.doubly", 1);
	relations.sameGeneration = ecrs.datalog.derived(program, "hammer.sameGeneration", 1);
	relations.odd = ecrs.datalog.derived(program, "hammer.odd", 1);
	relations.even = ecrs.datalog.derived(program, "hammer.even", 1);
	relations.unreached = ecrs.datalog.derived(program, "hammer.unreached", 0);
	relations.viaTrait = ecrs.datalog.derived(program, "hammer.viaTrait", 1);

	mixin(ecrs.datalog.createVariables!("subject", "relative", "other", "subjectParent", "relativeParent"));
	immutable rootTerm = ecrs.relation.Term(cast(ecrs.registry.EntityId) root);
	ecrs.datalog.Status[16] statuses;
	size_t added = 0;
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.left, subject, relative), ecrs.datalog.atom(relations.edge, subject, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.left, subject, other), ecrs.datalog.atom(relations.left, subject, relative), ecrs.datalog.atom(relations.edge, relative, other));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.right, subject, relative), ecrs.datalog.atom(relations.edge, subject, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.right, subject, other), ecrs.datalog.atom(relations.edge, subject, relative), ecrs.datalog.atom(relations.right, relative, other));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.doubly, subject, relative), ecrs.datalog.atom(relations.edge, subject, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.doubly, subject, other), ecrs.datalog.atom(relations.doubly, subject, relative), ecrs.datalog.atom(relations.doubly, relative, other));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.sameGeneration, subject, relative), ecrs.datalog.atom(relations.edge, other, subject), ecrs.datalog.atom(relations.edge, other, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.sameGeneration, subject, relative), ecrs.datalog.atom(relations.edge, subjectParent, subject), ecrs.datalog.atom(relations.sameGeneration, subjectParent, relativeParent), ecrs.datalog.atom(relations.edge, relativeParent, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.odd, subject, relative), ecrs.datalog.atom(relations.edge, subject, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.even, subject, relative), ecrs.datalog.atom(relations.odd, subject, other), ecrs.datalog.atom(relations.edge, other, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.odd, subject, relative), ecrs.datalog.atom(relations.even, subject, other), ecrs.datalog.atom(relations.edge, other, relative));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.unreached, subject), ecrs.datalog.atom(relations.node, subject), ecrs.datalog.negate(ecrs.datalog.atom(relations.left, rootTerm, subject)));
	statuses[added++] = ecrs.datalog.addRule(program, ecrs.datalog.atom(relations.viaTrait, subject, relative), ecrs.datalog.atom(relations.edgeWithTraits, subject, relative));

	foreach (status; statuses[0 .. added]) assert(status == ecrs.datalog.Status.ok, "datalog rule added");
	return relations;
}

// Checks every derived relation, and the trait relation from each binding pattern, against the references.
private void check(ref ecrs.datalog.Program program, ref Case testCase, ref Relations relations, uint traits, bc.threadpool.ThreadPool* pool, ref fp.algorithms.Random random, ulong seed) @trusted {
	void expect(Matrix got, Matrix want, const(char)* what) {
		scope(exit) release(got);
		scope(exit) release(want);
		if (equal(got, want)) return;
		cast(void) fp.io.print(fp.io.Console.error, "hammer: seed ", seed, ", size ", testCase.size, ", traits ", traits, ": ", what, " disagrees\n");
		assert(false, "datalog answer disagrees with the reference");
	}

	auto closure = transitive(testCase.adjacency);
	scope(exit) release(closure);
	Matrix copy() {
		auto copied = matrix(testCase.size);
		fp.lifecycle.copy(copied.cells[0 .. testCase.size * testCase.size], closure.cells[0 .. testCase.size * testCase.size]);
		return copied;
	}

	// Unbound, then each binding pattern: a bound target reads the derived relation's own index, which evaluation extended round by round.
	void expectAll(ecrs.registry.ComponentId relation, Matrix want, const(char)* what) {
		scope(exit) release(want);
		immutable from = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
		immutable to = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
		expect(answers(program, testCase, relation, pool), restrict(want, anyNode, anyNode), what);
		expect(answers(program, testCase, relation, pool, testCase.nodes[from]), restrict(want, from, anyNode), what);
		expect(answers(program, testCase, relation, pool, ecrs.registry.invalidEntity, testCase.nodes[to]), restrict(want, anyNode, to), what);
		expect(answers(program, testCase, relation, pool, testCase.nodes[from], testCase.nodes[to]), restrict(want, from, to), what);
	}
	expectAll(relations.left, copy(), "left-linear closure");
	expectAll(relations.right, copy(), "right-linear closure");
	expectAll(relations.doubly, copy(), "doubly recursive closure");
	expectAll(relations.sameGeneration, sameGeneration(testCase.adjacency), "same generation");
	expectAll(relations.odd, parity(testCase.adjacency, Parity.odd), "odd paths");
	expectAll(relations.even, parity(testCase.adjacency, Parity.even), "even paths");

	auto unreached = matrix(testCase.size);
	ecrs.datalog.Atom[1] queried = [ecrs.datalog.atom(relations.unreached, ecrs.datalog.variable(0))];
	immutable status = ecrs.datalog.query(program, testCase.context, queried[], (bindings) {
		unreached[testCase.indexOf[bindings[0]], 0] = true;
		return true;
	}, pool);
	assert(status == ecrs.datalog.Status.ok, "datalog query succeeded");
	auto wantUnreached = matrix(testCase.size);
	foreach (i; 0 .. testCase.size) wantUnreached[i, 0] = !closure[0, i];
	expect(unreached, wantUnreached, "negation");

	auto traited = withTraits(testCase.adjacency, traits);
	scope(exit) release(traited);
	expect(answers(program, testCase, relations.viaTrait, pool), restrict(traited, anyNode, anyNode), "trait closure (derived copy)");
	expect(answers(program, testCase, relations.edgeWithTraits, pool), restrict(traited, anyNode, anyNode), "trait closure (unbound)");
	immutable from = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
	immutable to = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
	expect(answers(program, testCase, relations.edgeWithTraits, pool, testCase.nodes[from]), restrict(traited, from, anyNode), "trait closure (owner bound)");
	expect(answers(program, testCase, relations.edgeWithTraits, pool, ecrs.registry.invalidEntity, testCase.nodes[to]), restrict(traited, anyNode, to), "trait closure (target bound)");
	expect(answers(program, testCase, relations.edgeWithTraits, pool, testCase.nodes[from], testCase.nodes[to]), restrict(traited, from, to), "trait closure (both bound)");
}

// Renumbers every entity but 0 by a random permutation.
private void shuffle(ref Case testCase, ref fp.algorithms.Random random) @trusted {
	immutable slots = fp.dynarray.size(testCase.context.indexTable);
	auto order = cast(size_t*) fp.pointer.allocator(null, slots * size_t.sizeof);
	assert(order !is null, "permutation allocated");
	scope(exit) cast(void) fp.pointer.allocator(order, 0);
	foreach (slot; 0 .. slots) order[slot] = slot;
	foreach_reverse (slot; 2 .. slots) {
		immutable other = 1 + cast(uint) fp.algorithms.randomBelow(random, slot);
		immutable swapped = order[slot];
		order[slot] = order[other];
		order[other] = swapped;
	}
	assert(ecrs.context.reorderEntities(testCase.context, order[0 .. slots]), "entities reordered");
	// order[new] = old, so each node's new id is the slot whose order entry holds its old id.
	foreach (i; 0 .. testCase.size)
		foreach (slot; 0 .. slots) {
			if (order[slot] != testCase.nodes[i]) continue;
			testCase.nodes[i] = cast(ecrs.registry.EntityId) slot;
			break;
		}
	rebuildIndex(testCase);
}

@system unittest {
	enum cases = 300;
	auto three = bc.threadpool.create(3);
	scope(exit) bc.threadpool.free(three);
	auto one = bc.threadpool.create(1);
	scope(exit) bc.threadpool.free(one);
	bc.threadpool.ThreadPool*[3] pools = [null, one, three];
	scope(exit) ecrs.registry.setRelationTraits(ecrs.registry.componentId!(Edge, traitUnique)(), 0);

	foreach (seed; 1 .. cases + 1) {
		auto random = fp.algorithms.createRandom(seed);
		auto testCase = makeCase(random);
		scope(exit) release(testCase);
		ecrs.datalog.Program program;
		scope(exit) ecrs.datalog.free(program);
		// The negation rule names node 0 as a constant.
		assert(ecrs.datalog.attach(testCase.context, program), "program attached");
		scope(exit) assert(ecrs.datalog.detach(testCase.context, program), "program detached");
		auto relations = declare(program, testCase.nodes[0]);

		immutable traits = cast(uint) fp.algorithms.randomBelow(random, 8);
		ecrs.registry.setRelationTraits(relations.edgeWithTraits, traits);
		auto pool = pools[seed % 3];
		check(program, testCase, relations, traits, pool, random, seed);

		// Mutate: drop and add a few edges, then compare again.
		foreach (_; 0 .. 1 + cast(uint) fp.algorithms.randomBelow(random, 4)) {
			immutable from = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
			immutable to = cast(uint) fp.algorithms.randomBelow(random, testCase.size);
			immutable toggled = testCase.adjacency[from, to] ? Presence.absent : Presence.present;
			setEdge(testCase, from, to, toggled);
		}
		check(program, testCase, relations, traits, pools[(seed + 1) % 3], random, seed);

		// Renumber: rule constants, derived facts and indexes must follow.
		shuffle(testCase, random);
		check(program, testCase, relations, traits, pools[(seed + 2) % 3], random, seed);
	}
}
