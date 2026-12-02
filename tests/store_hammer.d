/// Model test for `ecrs.context`: a random walk of entity and component changes, transactions kept and rolled back, renumberings and compactions, some under an allocator that refuses, each step checked against a plain array model that names entities by handles no renumbering changes.
module store_hammer;


static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.algorithms;
static import fp.dynarray;
static import fp.io;
static import fp.pointer;
static import fp.testing;

@nogc nothrow:


private struct Value { int value; }
private alias Link = ecrs.relation.Relation!1;

private enum size_t handles = 40;
private enum size_t noHandle = fp.pointer.notFound;

// Whether `pickHandle` looks for a handle whose entity is live or one that is free.
private enum Liveness { dead, live }

// What the store should hold for one handle: its entity's current id, and its components.
private struct Expected {
	bool live;
	ecrs.registry.EntityId id;
	bool hasValue;
	int value;
	size_t link = noHandle; // the handle its `Link` points at
}

private struct Walk {
	ecrs.context.Context context;
	Expected[handles] expected;
	Expected[handles] atBegin; // the model when the open transaction began
	fp.algorithms.Random random;
	ulong seed;
	size_t step;
	size_t refusals;
}

private void fail(ref Walk walk, const(char)[] what) {
	cast(void) fp.io.print(fp.io.Console.error, "store_hammer: seed ", walk.seed, ", step ", walk.step, ": ", what, "\n");
	assert(false, "the store disagrees with its model");
}

// The store holds exactly what the model expects, and its own views agree.
private void check(ref Walk walk) @trusted {
	size_t live = 0;
	foreach (ref model; walk.expected) {
		if (!model.live) continue;
		++live;
		if (ecrs.context.hasComponent!Value(walk.context, model.id) != model.hasValue) fail(walk, "a value is present or absent wrongly");
		if (model.hasValue && ecrs.context.getComponent!Value(walk.context, model.id).value != model.value) fail(walk, "a value differs");
		if (ecrs.context.hasComponent!Link(walk.context, model.id) != (model.link != noHandle)) fail(walk, "a link is present or absent wrongly");
		if (model.link != noHandle && ecrs.context.getComponent!Link(walk.context, model.id).related[0] != walk.expected[model.link].id) fail(walk, "a link names the wrong entity");
	}
	size_t counted = 0;
	foreach (entity; ecrs.context.entities(walk.context)) counted += entity != ecrs.registry.invalidEntity;
	if (counted != live) fail(walk, "the live entities differ in number");
	if (!ecrs.context.inTransaction(walk.context) && !ecrs.context.validateInvariants(walk.context)) fail(walk, "the store's owners and index lists disagree");
}

private size_t pickHandle(ref Walk walk, Liveness wanted) {
	immutable start = fp.algorithms.randomBelow(walk.random, handles);
	foreach (i; 0 .. handles)
		if (walk.expected[(start + i) % handles].live == (wanted == Liveness.live)) return (start + i) % handles;
	return noHandle;
}

// Removes `handle`'s link in store and model.
// False, changing nothing, if the store refused.
private bool unlink(ref Walk walk, size_t handle) {
	if (!ecrs.context.removeComponent!Link(walk.context, walk.expected[handle].id)) return false;
	walk.expected[handle].link = noHandle;
	return true;
}

// Removes entity `handle` once nothing links to it.
// False if the store refused any part; what was done, the model records.
private bool remove(ref Walk walk, size_t handle) {
	foreach (other; 0 .. handles)
		if (walk.expected[other].live && walk.expected[other].link == handle && !unlink(walk, other)) return false;
	if (!ecrs.context.removeEntity(walk.context, walk.expected[handle].id)) return false;
	walk.expected[handle] = Expected.init;
	return true;
}

// Renumbers by a random permutation that keeps entity 0.
// False, changing nothing, if the store refused.
private bool reorder(ref Walk walk) @trusted {
	immutable slots = fp.dynarray.size(walk.context.indexTable);
	if (slots < 3) return true;
	auto order = cast(size_t*) fp.pointer.allocator(null, slots * size_t.sizeof);
	if (order is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(order, 0);
	foreach (i; 0 .. slots) order[i] = i;
	foreach_reverse (i; 2 .. slots) {
		immutable other = 1 + fp.algorithms.randomBelow(walk.random, i);
		immutable swapped = order[i];
		order[i] = order[other];
		order[other] = swapped;
	}
	if (!ecrs.context.reorderEntities(walk.context, order[0 .. slots])) return false;
	foreach (ref model; walk.expected) {
		if (!model.live) continue;
		foreach (i; 0 .. slots)
			if (order[i] == model.id) {
				model.id = cast(ecrs.registry.EntityId) i;
				break;
			}
	}
	return true;
}

// Compacts the store.
// False, changing nothing, if the store refused.
private bool compact(ref Walk walk) {
	ecrs.registry.EntityId[handles] before;
	foreach (handle, ref entity; walk.expected) before[handle] = entity.id;
	if (!ecrs.context.compact(walk.context)) return false;
	// Live entities keep their order, so an entity's new id is one more than the live ids below its old one.
	foreach (handle, ref entity; walk.expected) {
		if (!entity.live) continue;
		ecrs.registry.EntityId below = 0;
		foreach (other; 0 .. handles) below += walk.expected[other].live && before[other] < before[handle];
		entity.id = below + 1;
	}
	return true;
}

// One random change to store and model.
// False if the store refused it, having changed neither beyond what the model recorded.
private bool change(ref Walk walk) @trusted {
	immutable inTransaction = ecrs.context.inTransaction(walk.context);
	switch (fp.algorithms.randomBelow(walk.random, 12)) {
		case 0: case 1: {
			immutable handle = pickHandle(walk, Liveness.dead);
			if (handle == noHandle) return true;
			immutable id = ecrs.context.addEntity(walk.context);
			if (id == ecrs.registry.invalidEntity) return false;
			walk.expected[handle] = Expected(true, id);
			return true;
		}
		case 2: {
			immutable handle = pickHandle(walk, Liveness.live);
			return handle == noHandle || remove(walk, handle);
		}
		case 3: case 4: {
			immutable handle = pickHandle(walk, Liveness.live);
			if (handle == noHandle) return true;
			immutable value = cast(int) fp.algorithms.randomBelow(walk.random, 1000);
			if (!ecrs.context.setComponent!Value(walk.context, walk.expected[handle].id, Value(value))) return false;
			walk.expected[handle].hasValue = true;
			walk.expected[handle].value = value;
			return true;
		}
		case 5: {
			immutable handle = pickHandle(walk, Liveness.live);
			if (handle == noHandle || !walk.expected[handle].hasValue) return true;
			if (!ecrs.context.removeComponent!Value(walk.context, walk.expected[handle].id)) return false;
			walk.expected[handle].hasValue = false;
			return true;
		}
		case 6: case 7: {
			immutable handle = pickHandle(walk, Liveness.live), to = pickHandle(walk, Liveness.live);
			if (handle == noHandle) return true;
			Link link;
			link.related[0] = walk.expected[to].id;
			if (!ecrs.context.setComponent!Link(walk.context, walk.expected[handle].id, link)) return false;
			walk.expected[handle].link = to;
			return true;
		}
		case 8: {
			immutable handle = pickHandle(walk, Liveness.live);
			return handle == noHandle || walk.expected[handle].link == noHandle || unlink(walk, handle);
		}
		case 9:
			if (inTransaction) {
				if (fp.algorithms.randomChance(walk.random, 1, 2)) ecrs.context.commitTransaction(walk.context);
				else {
					ecrs.context.rollbackTransaction(walk.context);
					walk.expected = walk.atBegin;
				}
			} else {
				walk.atBegin = walk.expected;
				ecrs.context.beginTransaction(walk.context);
			}
			return true;
		case 10: return inTransaction || reorder(walk);
		default: return inTransaction || compact(walk);
	}
}

@system unittest {
	// Every seed's walk agrees with its model after each step, refused or not.
	enum seeds = 60, steps = 400;
	size_t refusals = 0;
	foreach (seed; 1 .. seeds + 1) {
		Walk walk;
		walk.context = ecrs.context.create();
		scope(exit) ecrs.context.free(walk.context);
		walk.random = fp.algorithms.createRandom(seed);
		walk.seed = seed;
		foreach (step; 0 .. steps) {
			walk.step = step;
			immutable rationed = fp.algorithms.randomChance(walk.random, 1, 4);
			fp.pointer.Allocator previous;
			if (rationed) previous = fp.testing.limitAllocations(fp.algorithms.randomBelow(walk.random, 3));
			immutable done = change(walk);
			if (rationed) fp.testing.restoreAllocator(previous);
			if (!done && !rationed) fail(walk, "a change failed though nothing refused it");
			refusals += !done;
			check(walk);
		}
		if (ecrs.context.inTransaction(walk.context)) ecrs.context.rollbackTransaction(walk.context);
	}
	assert(refusals > seeds, "the rationed allocator refused some changes");
}
