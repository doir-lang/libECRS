/// Throughput of `ecrs.datalog` on classic workloads.
/// Each prints the best of several runs, every run starting from a fresh `Program`, so paying for the full recomputation.
///
/// Build with `dub build --config=datalog-bench --build=release`, to `bin/datalog-bench`.
/// Arguments: a size scale, then an optional substring that selects the "workload pool" lines to run.
module datalog_bench;


static import bc.thread;
static import bc.threadpool;
static import ecrs.context;
static import ecrs.datalog;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.io;
static import fp.string;
static import fp.string.numbers;

@nogc nothrow:


// Unlike `assert`, which a release build drops along with the call it checks.
private void require(bool ok) {
	if (!ok) fp.io.abort("datalog-bench: a call failed\n");
}

// Prints one row of the table, laid out by a C format pattern.
private void report(Arguments...)(const char* pattern, Arguments arguments) {
	auto formatted = fp.string.format(pattern, arguments);
	require(!formatted.isNull);
	auto row = formatted.get;
	scope(exit) fp.string.free(row);
	require(!fp.io.print(row).isNull);
}

private double now() @trusted {
	return bc.thread.monotonicNanoseconds() * 1e-9;
}

private alias Edge = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
private enum chainUnique = 201, dagUnique = 202, treeUnique = 203, traitUnique = 204;
private struct Node {}

private struct Graph {
	ecrs.context.Context context;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) nodes;
	size_t edges;
}

private Graph graph(size_t nodeCount) @trusted {
	Graph network;
	network.context = ecrs.context.create();
	foreach (i; 0 .. nodeCount) {
		immutable entity = ecrs.context.addEntity(network.context);
		require(entity != ecrs.registry.invalidEntity);
		require(fp.dynarray.pushBack(network.nodes, entity));
		require(ecrs.context.addComponent!Node(network.context, entity) !is null);
	}
	return network;
}
private void link(size_t unique)(ref Graph network, size_t from, size_t to) @trusted {
	require(fp.dynarray.pushBack(ecrs.context.ensureComponent!(Edge, unique)(network.context, network.nodes[from]).related, network.nodes[to]));
	++network.edges;
}
private void release(ref Graph network) @trusted {
	fp.dynarray.free(network.nodes);
	ecrs.context.free(network.context);
}

private size_t count(ref ecrs.datalog.Program program, ref ecrs.context.Context context, size_t relation, size_t arity) @trusted {
	size_t nodeCount = 0;
	ecrs.datalog.Atom[1] queried;
	queried[0] = arity == 1 ? ecrs.datalog.atom(relation, ecrs.datalog.variable(0)) : ecrs.datalog.atom(relation, ecrs.datalog.variable(0), ecrs.datalog.variable(1));
	require(ecrs.datalog.query(program, context, queried[], (bindings) { ++nodeCount; return true; }) == ecrs.datalog.Status.ok);
	return nodeCount;
}

private enum repeats = 3;
private __gshared const(char)[] filter = null;

// Runs `body`, which builds a program, evaluates it and returns the fact count, `repeats` times, and prints the best time.
private void measure(const(char)* name, const(char)* pool, scope size_t delegate() @nogc nothrow body) @trusted {
	auto formatted = fp.string.format("%s %s", name, pool);
	require(!formatted.isNull);
	auto label = formatted.get;
	scope(exit) fp.string.free(label);
	if (filter !is null && !fp.string.contains(label, filter)) return;
	double best = double.max;
	size_t facts;
	foreach (_; 0 .. repeats) {
		immutable start = now();
		facts = body();
		immutable elapsed = now() - start;
		if (elapsed < best) best = elapsed;
	}
	report("%-34s %-8s %10zu facts %9.3f ms %8.2f Mfacts/s\n", name, pool, facts, best * 1e3, facts / best * 1e-6);
}

extern (C) int main(int argc, char** argv) @trusted {
	int scale = 1;
	if (argc > 1) {
		auto parsed = fp.string.numbers.parseUnsigned(fp.string.sliceTerminated(argv[1]));
		require(!parsed.isNull);
		require(parsed.get.value <= int.max);
		scale = cast(int) parsed.get.value;
	}
	filter = argc > 2 ? fp.string.sliceTerminated(argv[2]) : null;
	size_t[5] poolSizes = [0, 1, 2, 4, 8];
	bc.threadpool.ThreadPool*[5] pools;
	foreach (i, workers; poolSizes) {
		pools[i] = workers == 0 ? null : bc.threadpool.create(workers);
		require(workers == 0 || pools[i] !is null);
	}
	scope(exit) {
		foreach (created; pools)
			if (created !is null) bc.threadpool.free(created);
	}
	const(char)*[5] poolNames = ["serial", "pool1", "pool2", "pool4", "pool8"];
	mixin(ecrs.datalog.createVariables!("subject", "relative", "other", "subjectParent", "relativeParent"));

	report("%-34s %-8s %16s %12s %17s\n", "workload".ptr, "pool".ptr, "derived".ptr, "best".ptr, "throughput".ptr);

	// Chain of n: the closure is n(n-1)/2 facts over n rounds of one new fact per source, the worst case for round count.
	{
		immutable nodeCount = 600 * scale;
		auto network = graph(nodeCount);
		scope(exit) release(network);
		foreach (i; 0 .. nodeCount - 1) link!chainUnique(network, i, i + 1);
		immutable edge = ecrs.registry.componentId!(Edge, chainUnique)();
		foreach (k, pool; pools) {
			measure("chain closure, left-linear", poolNames[k], () {
				ecrs.datalog.Program created;
				scope(exit) ecrs.datalog.free(created);
				immutable path = ecrs.datalog.derived(created, "bench.chainLeft", 1);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(path, subject, relative), ecrs.datalog.atom(edge, subject, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(path, subject, other), ecrs.datalog.atom(path, subject, relative), ecrs.datalog.atom(edge, relative, other)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.evaluate(created, network.context, pool) == ecrs.datalog.Status.ok);
				return count(created, network.context, path, 2);
			});
		}
		foreach (k, pool; pools) {
			measure("chain closure, doubly recursive", poolNames[k], () {
				ecrs.datalog.Program created;
				scope(exit) ecrs.datalog.free(created);
				immutable path = ecrs.datalog.derived(created, "bench.chainDoubly", 1);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(path, subject, relative), ecrs.datalog.atom(edge, subject, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(path, subject, other), ecrs.datalog.atom(path, subject, relative), ecrs.datalog.atom(path, relative, other)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.evaluate(created, network.context, pool) == ecrs.datalog.Status.ok);
				return count(created, network.context, path, 2);
			});
		}
	}

	// Sparse random DAG: few rounds, wide deltas, many index probes.
	{
		immutable nodeCount = 4000 * scale;
		auto network = graph(nodeCount);
		scope(exit) release(network);
		auto random = fp.algorithms.createRandom(7);
		foreach (i; 0 .. nodeCount - 1)
			foreach (k; 0 .. 2) {
				immutable span = 1 + fp.algorithms.randomBelow(random, 40);
				if (i + span < nodeCount) link!dagUnique(network, i, i + span);
			}
		immutable edge = ecrs.registry.componentId!(Edge, dagUnique)();
		foreach (k, pool; pools) {
			measure("random DAG closure, right-linear", poolNames[k], () {
				ecrs.datalog.Program created;
				scope(exit) ecrs.datalog.free(created);
				immutable reach = ecrs.datalog.derived(created, "bench.dagReach", 1);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(reach, subject, relative), ecrs.datalog.atom(edge, subject, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(reach, subject, other), ecrs.datalog.atom(edge, subject, relative), ecrs.datalog.atom(reach, relative, other)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.evaluate(created, network.context, pool) == ecrs.datalog.Status.ok);
				return count(created, network.context, reach, 2);
			});
		}

		// The same closure read through a trait: no fixpoint, a BFS per source.
		immutable traitEdge = ecrs.registry.componentId!(Edge, traitUnique)();
		foreach (i; 0 .. nodeCount)
			if (ecrs.context.hasComponent!(Edge, dagUnique)(network.context, network.nodes[i]))
				foreach (target; fp.dynarray.slice(ecrs.context.getComponent!(Edge, dagUnique)(network.context, network.nodes[i]).related))
					require(fp.dynarray.pushBack(ecrs.context.ensureComponent!(Edge, traitUnique)(network.context, network.nodes[i]).related, target));
		ecrs.registry.setRelationTraits(traitEdge, ecrs.registry.RelationTrait.transitive);
		scope(exit) ecrs.registry.setRelationTraits(traitEdge, 0);
		measure("random DAG closure, trait query", "serial", () {
			ecrs.datalog.Program created;
			scope(exit) ecrs.datalog.free(created);
			return count(created, network.context, traitEdge, 2);
		});
		foreach (k, pool; pools) {
			measure("random DAG closure, trait derived", poolNames[k], () {
				ecrs.datalog.Program created;
				scope(exit) ecrs.datalog.free(created);
				immutable copy = ecrs.datalog.derived(created, "bench.dagTrait", 1);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(copy, subject, relative), ecrs.datalog.atom(traitEdge, subject, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.evaluate(created, network.context, pool) == ecrs.datalog.Status.ok);
				return count(created, network.context, copy, 2);
			});
		}

		// Negation over the closure: a second stratum.
		immutable node = ecrs.registry.componentId!Node();
		foreach (k, pool; pools) {
			measure("DAG closure + negated stratum", poolNames[k], () {
				ecrs.datalog.Program created;
				scope(exit) ecrs.datalog.free(created);
				immutable reach = ecrs.datalog.derived(created, "bench.dagReach2", 1);
				immutable unreached = ecrs.datalog.derived(created, "bench.dagUnreached", 0);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(reach, subject, relative), ecrs.datalog.atom(edge, subject, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(reach, subject, other), ecrs.datalog.atom(edge, subject, relative), ecrs.datalog.atom(reach, relative, other)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(unreached, subject), ecrs.datalog.atom(node, subject), ecrs.datalog.negate(ecrs.datalog.atom(reach, ecrs.relation.Term(network.nodes[0]), subject))) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.evaluate(created, network.context, pool) == ecrs.datalog.Status.ok);
				return count(created, network.context, unreached, 1);
			});
		}

		// An up-to-date evaluate is a generation check per input.
		if (filter is null || fp.string.contains("up-to-date evaluate serial", filter)) {
			ecrs.datalog.Program created;
			scope(exit) ecrs.datalog.free(created);
			immutable reach = ecrs.datalog.derived(created, "bench.dagReach3", 1);
			require(ecrs.datalog.addRule(created, ecrs.datalog.atom(reach, subject, relative), ecrs.datalog.atom(edge, subject, relative)) == ecrs.datalog.Status.ok);
			require(ecrs.datalog.addRule(created, ecrs.datalog.atom(reach, subject, other), ecrs.datalog.atom(edge, subject, relative), ecrs.datalog.atom(reach, relative, other)) == ecrs.datalog.Status.ok);
			require(ecrs.datalog.evaluate(created, network.context) == ecrs.datalog.Status.ok);
			enum calls = 1_000_000;
			immutable start = now();
			foreach (i; 0 .. calls) require(ecrs.datalog.evaluate(created, network.context) == ecrs.datalog.Status.ok);
			report("%-34s %-8s %10d calls %9.3f ms %8.1f ns/call\n", "up-to-date evaluate".ptr, "serial".ptr,
				calls, (now() - start) * 1e3, (now() - start) / calls * 1e9);
		}
	}

	// Same generation on a binary tree: joins through two base indexes and a derived relation, in wide rounds.
	{
		immutable depth = 8 + (scale > 1 ? 1 : 0);
		immutable nodeCount = (1 << (depth + 1)) - 1;
		auto network = graph(nodeCount);
		scope(exit) release(network);
		foreach (i; 1 .. nodeCount) link!treeUnique(network, (i - 1) / 2, i);
		immutable edge = ecrs.registry.componentId!(Edge, treeUnique)();
		foreach (k, pool; pools) {
			measure("same generation, binary tree", poolNames[k], () {
				ecrs.datalog.Program created;
				scope(exit) ecrs.datalog.free(created);
				immutable sameGeneration = ecrs.datalog.derived(created, "bench.sg", 1);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(sameGeneration, subject, relative), ecrs.datalog.atom(edge, other, subject), ecrs.datalog.atom(edge, other, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.addRule(created, ecrs.datalog.atom(sameGeneration, subject, relative), ecrs.datalog.atom(edge, subjectParent, subject), ecrs.datalog.atom(sameGeneration, subjectParent, relativeParent), ecrs.datalog.atom(edge, relativeParent, relative)) == ecrs.datalog.Status.ok);
				require(ecrs.datalog.evaluate(created, network.context, pool) == ecrs.datalog.Status.ok);
				return count(created, network.context, sameGeneration, 2);
			});
		}
	}
	return 0;
}
