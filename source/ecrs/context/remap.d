/// Entity renumbering, compaction, remap hooks, and storage sorting on a `Context`.
module ecrs.context.remap;

static import ecrs.context.store;
import ecrs.context.store : getStorage, hasStorage, structureFree, validateInvariants;
static import ecrs.registry;
static import ecrs.storage;
import ecrs.storage : relabel;
static import fp.algorithms;
static import fp.dynarray;
import fp.dynarray : clear, pushBack, removeAt, removeLast, size;
static import fp.pointer;

@nogc nothrow:


// --- remap hooks -------------------------------------------------------------

/// Registers a callback that is notified whenever entities in `self` are renumbered (such as by `reorderEntities`, `swapEntities`, or `compact`), so external structures holding `EntityId`s stay in sync.
/// `userData` is forwarded unchanged to `hook`.
///
/// Returns `false` if allocation fails.
///
/// Params:
///   self = Context whose entity renumberings invoke `hook`.
///   hook = Callback invoked with `userData` and the old-to-new entity remap table.
///   userData = Opaque pointer forwarded unchanged to `hook`.
///
/// Returns: True if the hook was registered, or false if allocation failed.
///
/// Examples:
/// ---
/// static void onRemap(void*, const(ecrs.context.EntityId)[]) @nogc nothrow {}
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(addRemapHook(context, &onRemap, null));
/// ---
bool addRemapHook(ref ecrs.context.store.Context self, ecrs.context.store.RemapHookFunction hook, void* userData) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(hook !is null, "remap hook is null");

	return self.remapHooks.pushBack(ecrs.context.store.RemapHook(hook, userData));
}

/// Unregisters the hook added with exactly `hook` and `userData`, returning false if there is none.
///
/// Params:
///   self = Context from which to unregister the hook.
///   hook = Remap callback registered with `addRemapHook`.
///   userData = Opaque pointer paired with `hook` at registration.
///
/// Returns: True if a matching hook was found and removed, or false otherwise.
///
/// Examples:
/// ---
/// static void onRemap(void*, const(ecrs.context.EntityId)[]) @nogc nothrow {}
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(addRemapHook(context, &onRemap, null));
/// assert(removeRemapHook(context, &onRemap, null));
/// assert(!removeRemapHook(context, &onRemap, null));
/// ---
bool removeRemapHook(ref ecrs.context.store.Context self, ecrs.context.store.RemapHookFunction hook, void* userData) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(hook !is null, "remap hook is null");

	foreach (i; 0 .. self.remapHooks.size)
		if (self.remapHooks[i].hook is hook && self.remapHooks[i].userData is userData) {
			cast(void) self.remapHooks.removeAt(i);
			return true;
		}
	return false;
}


// --- entity renumbering and compaction ---------------------------------------

/// Renumbers all entities according to `order`, where `order[newId]` is the old entity id moving to `newId` (with `order[0] == invalidEntity`).
/// Updates component owners, components with `remapEntities` hooks, the freelist, and registered remap hooks in one step without moving any component data in memory.
///
/// Returns `false` if allocation fails, leaving `self` unchanged.
///
/// Params:
///   self = Context whose entities are renumbered.
///   order = Permutation of all entity ids where `order[i]` becomes id `i`.
///
/// Returns: True on success, or false if allocation failed leaving `self` unchanged.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId first = ecrs.context.addEntity(context), second = ecrs.context.addEntity(context);
/// *ecrs.context.addComponent!int(context, first) = 10;
/// immutable size_t[3] order = [0, 2, 1];
/// assert(reorderEntities(context, order[]));
/// assert(ecrs.context.getComponent!int(context, second) == 10);
/// ---
bool reorderEntities(ref ecrs.context.store.Context self, const(size_t)[] order) @trusted {
	assert(order.length == self.indexTable.size, "order for different number of entities");
	assert(order.length == 0 || order[0] == ecrs.registry.invalidEntity, "order moves invalid entity");

	auto remap = ecrs.storage.buildRemap(order);
	if (remap is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(remap, 0);
	if (!renumber(self, order, remap[0 .. order.length])) return false;

	assert(self.validateInvariants, "renumbering broke store invariants");
	return true;
}

/// Swaps the ids of entities `first` and `second` (defaulting `second` to the last slot in the entity table) and updates all entity references via `reorderEntities`.
///
/// Returns `false` if allocation fails, leaving `self` unchanged.
///
/// Params:
///   self = Context containing the entities to swap.
///   first = First entity id to exchange.
///   second = Second entity id to exchange, defaulting to the last entity slot.
///
/// Returns: True on success, or false if allocation failed leaving `self` unchanged.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId first = ecrs.context.addEntity(context), second = ecrs.context.addEntity(context);
/// *ecrs.context.addComponent!int(context, first) = 10;
/// assert(swapEntities(context, first, second));
/// assert(ecrs.context.getComponent!int(context, second) == 10);
/// ---
bool swapEntities(ref ecrs.context.store.Context self, ecrs.registry.EntityId first, ecrs.registry.EntityId second = ecrs.registry.EntityId.max) @trusted {
	immutable entityTotal = self.indexTable.size;
	immutable resolvedSecond = second == ecrs.registry.EntityId.max ? cast(ecrs.registry.EntityId)(entityTotal - 1) : second;
	assert(first < entityTotal, "swapping first entity past table");
	assert(resolvedSecond < entityTotal, "swapping second entity past table");
	assert(first != ecrs.registry.invalidEntity, "swapping invalid first entity");
	assert(resolvedSecond != ecrs.registry.invalidEntity, "swapping invalid second entity");
	auto order = cast(size_t*) fp.pointer.allocator(null, entityTotal * size_t.sizeof);
	if (order is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(order, 0);
	foreach (i; 0 .. entityTotal) order[i] = i;
	order[first] = resolvedSecond;
	order[resolvedSecond] = first;

	assert(order[first] == resolvedSecond, "swap did not exchange a");
	assert(order[resolvedSecond] == first, "swap did not exchange b");
	return self.reorderEntities(order[0 .. entityTotal]);
}

/// Packs all live entities into contiguous ids `0 .. entityCount` (preserving their relative order), removes freed slots from the entity table, and clears the freelist.
/// Any remaining references to freed entities are rewritten to `invalidEntity` so they cannot accidentally alias future entities.
///
/// Returns `false` if allocation fails, leaving `self` unchanged.
///
/// Params:
///   self = Context to compact.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId first = ecrs.context.addEntity(context), second = ecrs.context.addEntity(context);
/// *ecrs.context.addComponent!int(context, second) = 10;
/// assert(ecrs.context.removeEntity(context, first));
/// assert(compact(context));
/// assert(ecrs.context.getComponent!int(context, 1) == 10);
/// ---
bool compact(ref ecrs.context.store.Context self) @trusted {
	assert(!self.transaction, ecrs.context.store.notInTransaction);

	immutable entityTotal = self.indexTable.size;
	immutable freedCount = self.freelist.size;
	if (freedCount == 0) return true;

	auto freed = cast(bool*) fp.pointer.allocator(null, entityTotal * bool.sizeof);
	if (freed is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(freed, 0);
	foreach (entity; 0 .. entityTotal) freed[entity] = false;
	foreach (i; 0 .. freedCount) freed[self.freelist[i]] = true;

	auto order = cast(size_t*) fp.pointer.allocator(null, entityTotal * size_t.sizeof);
	if (order is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(order, 0);
	size_t live = 0, dead = entityTotal - freedCount;
	foreach (entity; 0 .. entityTotal)
		order[freed[entity] ? dead++ : live++] = entity;
	assert(order[0] == ecrs.registry.invalidEntity, "compaction moves invalid entity");
	assert(live == entityTotal - freedCount, "live entity count mismatch during compaction");
	assert(dead == entityTotal, "freed entity count mismatch during compaction");

	auto remap = ecrs.storage.buildRemap(order[0 .. entityTotal]);
	if (remap is null) return false;
	scope(exit) cast(void) fp.pointer.allocator(remap, 0);
	foreach (entity; 0 .. entityTotal)
		if (freed[entity]) remap[entity] = ecrs.registry.invalidEntity;

	if (!renumber(self, order[0 .. entityTotal], remap[0 .. entityTotal])) return false;
	// The tail now holds the freed ids, whose index lists removeEntity released.
	cast(void) self.indexTable.removeLast(freedCount);
	self.freelist.clear();

	assert(self.validateInvariants, "compaction broke store invariants");
	assert(self.indexTable.size == entityTotal - freedCount, "compaction kept freed entities");
	return true;
}


// --- storage sorting ---------------------------------------------------------

/// Sorts `componentId`'s storage so components are laid out in ascending owning-entity order for better cache locality.
/// Because sorting moves component data between slots, any existing pointers into that storage are invalidated.
///
/// Returns `false` if allocation fails, leaving the storage unchanged.
///
/// Params:
///   self = Context owning the component storage.
///   componentId = Registered component type identifier.
///   elementSize = Expected byte size per element, or `Storage.unknownSize` to skip checking.
///
/// Returns: True on success, or false if allocation failed.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(sortByOwner(context, ecrs.registry.componentId!int()));
/// ---
bool sortByOwner(ref ecrs.context.store.Context self, ecrs.registry.ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(!self.transaction, ecrs.context.store.notInTransaction);

	if (!self.hasStorage(componentId)) return true;
	assert(elementSize == ecrs.storage.Storage.unknownSize || elementSize == self.storages[componentId].elementSize, "sorting storage with wrong element size");
	immutable sorted = ecrs.storage.sortByOwner(self.storages[componentId], componentId, self.indexTable);

	assert(!sorted || self.validateInvariants, "sort broke store invariants");
	return sorted;
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type to sort.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(sortByOwner!(int, 1)(context));
/// ---
template sortByOwner(T, size_t unique = 0) {
	bool sortByOwner(ref ecrs.context.store.Context self) {
		assert(self.structureFree, ecrs.context.store.structuralChange);
		assert(!self.transaction, ecrs.context.store.notInTransaction);

		auto storage = self.getStorage!(T, unique)();
		immutable sorted = storage !is null && ecrs.storage.sortByOwner!(T, unique)(*storage, self.indexTable);

		assert(!sorted || self.validateInvariants, "sort broke store invariants");
		return sorted;
	}
}

/// Ditto, for each of the listed component types; each storage it could not sort is left as it was.
///
/// Params:
///   Ts = Component types whose storages should be sorted into entity order.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId first = ecrs.context.addEntity(context), second = ecrs.context.addEntity(context);
/// *ecrs.context.addComponent!int(context, second) = 2;
/// *ecrs.context.addComponent!int(context, first) = 1;
/// assert(sortByOwner!(int, short)(context));
/// assert(ecrs.storage.slotOwnersOf(*ecrs.context.getStorage!int(context)) == [first, second]);
/// ---
template sortByOwner(Ts...) if (Ts.length != 1 || !is(typeof(Ts[0]) : ecrs.registry.ComponentId)) {
	bool sortByOwner(ref ecrs.context.store.Context self) {
		assert(self.structureFree, ecrs.context.store.structuralChange);
		assert(!self.transaction, ecrs.context.store.notInTransaction);

		bool sorted = true;
		static foreach (T; Ts) {{
			auto storage = self.getStorage!T();
			sorted &= storage !is null && ecrs.storage.sortByOwner!T(*storage, self.indexTable);
		}}

		assert(!sorted || self.validateInvariants, "sort broke store invariants");
		return sorted;
	}
}

/// Sorts every component storage into entity order, as `sortByOwner` does.
///
/// Returns false if allocation fails for any storage; each one it could not sort is left as it was.
///
/// Params:
///   self = Context whose storages are sorted.
///
/// Returns: True if every storage was sorted, or false if allocation failed for any storage.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(sortAllByOwner(context));
/// ---
bool sortAllByOwner(ref ecrs.context.store.Context self) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(!self.transaction, ecrs.context.store.notInTransaction);

	bool sorted = true;
	foreach (id; 0 .. self.storages.size)
		if (self.storages[id].elementSize != ecrs.storage.Storage.unknownSize)
			sorted &= ecrs.storage.sortByOwner(self.storages[id], id, self.indexTable);

	assert(!sorted || self.validateInvariants, "sort broke store invariants");
	return sorted;
}


// --- helpers -----------------------------------------------------------------

// Renumbers every holder at once: the index lists, storage owners, components with a remap hook, the freelist and external hooks.
private bool renumber(ref ecrs.context.store.Context self, const(size_t)[] order, const(ecrs.registry.EntityId)[] remap) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(!self.transaction, ecrs.context.store.notInTransaction);

	auto table = self.indexTable;
	// The only step that can fail goes first, so a failure leaves every holder untouched.
	if (!fp.algorithms.applyPermutation(order, (first, second) {
		auto swapped = table[first];
		table[first] = table[second];
		table[second] = swapped;
	})) return false;

	foreach (id; 0 .. self.storages.size)
		if (self.storages[id].elementSize != ecrs.storage.Storage.unknownSize)
			self.storages[id].relabel(remap);
	foreach (i; 0 .. self.freelist.size) {
		assert(self.freelist[i] < remap.length, "freed id past remap");
		self.freelist[i] = remap[self.freelist[i]];
	}
	foreach (i; 0 .. self.remapHooks.size)
		self.remapHooks[i].hook(self.remapHooks[i].userData, remap);

	assert(remap.length == 0 || remap[ecrs.registry.invalidEntity] == ecrs.registry.invalidEntity, "renumbering moved invalid entity");
	return true;
}


@system unittest {
	// Every allocation failure leaves the context as it was.
	static import fp.testing;
	struct Payload { int value; }
	auto context = ecrs.context.store.create();
	scope(exit) ecrs.context.store.free(context);

	ecrs.context.store.Context unreserved;
	auto previous = fp.testing.limitAllocations(0);
	assert(ecrs.context.store.addEntity(unreserved) == ecrs.registry.invalidEntity, "addEntity returns invalidEntity when allocation is refused");
	fp.testing.restoreAllocator(previous);
	assert(ecrs.context.store.entityCount(unreserved) == 0, "a refused first addEntity leaves the context empty");

	ecrs.registry.EntityId entity = ecrs.context.store.addEntity(context);
	immutable id = ecrs.registry.componentId!Payload();
	foreach (allowed; 0 .. 16) {
		previous = fp.testing.limitAllocations(allowed);
		const payload = ecrs.context.store.addComponent!Payload(context, entity);
		fp.testing.restoreAllocator(previous);
		if (payload !is null) break;
		assert(!ecrs.context.store.hasComponent(context, entity, id), "entity does not have component");
	}
	assert(ecrs.context.store.hasComponent(context, entity, id), "entity has component");

	ecrs.registry.EntityId other = ecrs.context.store.addEntity(context);
	previous = fp.testing.limitAllocations(0);
	assert(!ecrs.context.store.removeEntity(context, entity), "entity removal failed under refusal");
	assert(!swapEntities(context, entity, other), "entity swap failed under refusal");
	fp.testing.restoreAllocator(previous);
	assert(ecrs.context.store.hasComponent(context, entity, id), "refused removal and swap keep the component");
	assert(ecrs.context.store.entityCount(context) == 3, "refused removal and swap keep every entity");

	assert(ecrs.context.store.removeEntity(context, other), "entity was removed");
	previous = fp.testing.limitAllocations(0);
	assert(!compact(context), "compaction failed under refusal");
	fp.testing.restoreAllocator(previous);
	assert(context.freelist.size == 1, "a refused compaction keeps the freelist");
	assert(compact(context), "context compacted cleanly");
	assert(context.freelist.size == 0, "compaction empties the freelist");

	// The remap allocates first, so the second allocation failing reaches the permutation itself.
	assert(context.indexTable.size == 2, "compaction shrank the table to the live entities");
	immutable size_t[2] order = [0, 1];
	previous = fp.testing.limitAllocations(1);
	assert(!reorderEntities(context, order[]), "entity reorder failed under refusal");
	fp.testing.restoreAllocator(previous);
	assert(ecrs.context.store.hasComponent(context, entity, id), "entity has component");
}

@system unittest {
	// Const access, swapEntities, reorderEntities and sortByOwner.
	struct Score { int value; }

	auto context = ecrs.context.store.create();
	scope(exit) ecrs.context.store.free(context);

	ecrs.registry.EntityId first = ecrs.context.store.addEntity(context);
	*ecrs.context.store.addComponent!Score(context, first) = Score(30);
	ecrs.registry.EntityId second = ecrs.context.store.addEntity(context);
	*ecrs.context.store.addComponent!Score(context, second) = Score(10);
	ecrs.registry.EntityId third = ecrs.context.store.addEntity(context);
	*ecrs.context.store.addComponent!Score(context, third) = Score(20);

	const(ecrs.context.store.Context)* constContext = &context;
	assert(ecrs.context.store.getComponent!Score(*constContext, first).value == 30, "a const context reads the component");

	assert(swapEntities(context, first, third), "entities were swapped");
	assert(ecrs.context.store.getComponent!Score(context, first).value == 20, "the swap moved third's score to first");
	assert(ecrs.context.store.getComponent!Score(context, third).value == 30, "the swap moved first's score to third");
	assert(swapEntities(context, first, third), "entities were swapped");

	// With one entity named, the other is the last slot.
	immutable lastId = cast(ecrs.registry.EntityId)(context.indexTable.size - 1);
	assert(lastId == third, "the last slot is the third entity");
	assert(swapEntities(context, first), "entities were swapped");
	assert(ecrs.context.store.getComponent!Score(context, lastId).value == 30, "swapping with the default moved first's score to the last slot");
	assert(swapEntities(context, first), "entities were swapped");

	immutable size_t[4] order = [0, 3, 2, 1];
	assert(reorderEntities(context, order[]), "entities were reordered");
	assert(ecrs.context.store.getComponent!Score(context, 1).value == 20, "entity 1 holds the score order[1] named");
	assert(ecrs.context.store.getComponent!Score(context, 2).value == 10, "entity 2 holds the score order[2] named");
	assert(ecrs.context.store.getComponent!Score(context, 3).value == 30, "entity 3 holds the score order[3] named");

	// A 3-cycle pins down that `order[i]` is the entity ending up at i, not where i goes.
	immutable size_t[4] cycle = [0, 3, 1, 2];
	assert(reorderEntities(context, cycle[]), "entities were reordered");
	assert(ecrs.context.store.getComponent!Score(context, 1).value == 30, "the 3-cycle moved entity 3's score to 1");
	assert(ecrs.context.store.getComponent!Score(context, 2).value == 20, "the 3-cycle moved entity 1's score to 2");
	assert(ecrs.context.store.getComponent!Score(context, 3).value == 10, "the 3-cycle moved entity 2's score to 3");

	assert(ecrs.storage.liveCount(*(*constContext).getStorage(ecrs.registry.componentId!Score(), Score.sizeof)) == 3, "renumbering keeps every score");

	struct NeverAdded { int value; }
	assert(sortByOwner(context, ecrs.registry.componentId!NeverAdded()), "storage sorted by owner");
	assert(sortByOwner(context, ecrs.registry.componentId!Score()), "storage sorted by owner");
	assert(sortAllByOwner(context), "all storages sorted by owner");
	auto storage = context.getStorage!Score();
	assert(ecrs.storage.slotOwnersOf(*storage) == [1, 2, 3], "sorting by owner puts slots in entity order");
}

@system unittest {
	// A renumbering reaches every holder without the caller naming any, past a freed entity in the table.
	static import ecrs.relation;
	alias Next = ecrs.relation.Relation!1;
	alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
	alias Typed = ecrs.relation.Relation!(1, ecrs.relation.Holds.terms);

	static struct Memo { ecrs.registry.EntityId cached; }
	static void remapMemo(void* data, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		auto memo = cast(Memo*) data;
		memo.cached = remap[memo.cached];
	}

	auto context = ecrs.context.store.create();
	scope(exit) ecrs.context.store.free(context);

	ecrs.registry.EntityId first = ecrs.context.store.addEntity(context);
	ecrs.registry.EntityId second = ecrs.context.store.addEntity(context);
	ecrs.registry.EntityId third = ecrs.context.store.addEntity(context);
	ecrs.registry.EntityId gone = ecrs.context.store.addEntity(context);
	assert(ecrs.context.store.removeEntity(context, gone), "entity was removed");

	ecrs.context.store.addComponent!Next(context, first).related[0] = second;
	ecrs.context.store.addComponent!Next(context, second).related[0] = third;
	ecrs.context.store.addComponent!Next(context, third).related[0] = ecrs.registry.invalidEntity;
	assert(ecrs.context.store.addComponent!Many(context, first).related.pushBack(third), "dynamic relation added with one entity");
	ecrs.context.store.addComponent!Typed(context, second).related[0] = ecrs.relation.Term(first);

	Memo memo = Memo(third);
	assert(addRemapHook(context, &remapMemo, &memo), "remap hook registered");

	// 1 -> 3, 2 -> 1, 3 -> 2; the freed 4 stays where it is.
	immutable size_t[5] order = [0, 2, 3, 1, 4];
	assert(reorderEntities(context, order[]), "entities were reordered");

	assert(ecrs.context.store.getComponent!Next(context, 3).related[0] == 1, "first's relation moved with it to 3 and names second's new id");
	assert(ecrs.context.store.getComponent!Next(context, 1).related[0] == 2, "second's relation moved with it to 1 and names third's new id");
	assert(ecrs.context.store.getComponent!Next(context, 2).related[0] == ecrs.registry.invalidEntity, "third's empty relation moved with it to 2");
	assert(ecrs.context.store.getComponent!Many(context, 3).related[0] == 2, "a dynamic relation's slot is relabelled");
	assert(ecrs.context.store.getComponent!Typed(context, 1).related[0].constant == 3, "a term relation's entity is relabelled");
	assert(ecrs.storage.owner(*context.getStorage!Next(), context.indexTable[3][ecrs.registry.componentId!Next()]) == 3, "the storage's slot owner is relabelled");
	assert(memo.cached == 2, "the remap hook relabelled its cached id");
	assert(context.freelist[0] == 4, "the freed entity stays on the freelist where it was");

	assert(removeRemapHook(context, &remapMemo, &memo), "remap hook removed");
	assert(!removeRemapHook(context, &remapMemo, &memo), "removing absent remap hook returns false");
	assert(swapEntities(context, 1, 2), "entities were swapped");
	assert(memo.cached == 2, "a removed remap hook no longer runs");
	assert(ecrs.context.store.getComponent!Next(context, 3).related[0] == 2, "swapping relabels the relation");
}

@system unittest {
	// compact renumbers live entities densely in order, shrinks the table, empties the freelist and invalidates references to freed entities.
	static import ecrs.relation;
	alias Next = ecrs.relation.Relation!1;
	struct Score { int value; }

	auto context = ecrs.context.store.create();
	scope(exit) ecrs.context.store.free(context);

	foreach (i; 1 .. 6) {
		ecrs.registry.EntityId entity = ecrs.context.store.addEntity(context);
		*ecrs.context.store.addComponent!Score(context, entity) = Score(i * 10);
	}
	ecrs.context.store.addComponent!Next(context, 5).related[0] = 3;
	ecrs.context.store.addComponent!Next(context, 1).related[0] = 4;
	assert(ecrs.context.store.removeEntity(context, 2), "entity was removed");
	assert(ecrs.context.store.removeEntity(context, 4), "entity was removed");

	assert(compact(context), "context compacted cleanly");
	assert(context.indexTable.size == 4, "compaction shrank the table to the live entities");
	assert(context.freelist.size == 0, "compaction empties the freelist");
	assert(ecrs.context.store.entityCount(context) == 4, "compaction keeps every live entity");
	assert(ecrs.context.store.getComponent!Score(context, 1).value == 10, "entity 1 keeps its score");
	assert(ecrs.context.store.getComponent!Score(context, 2).value == 30, "entity 3 moved down to 2");
	assert(ecrs.context.store.getComponent!Score(context, 3).value == 50, "entity 5 moved down to 3");
	assert(ecrs.context.store.getComponent!Next(context, 3).related[0] == 2, "a relation to a live entity follows its renumbering");
	assert(ecrs.context.store.getComponent!Next(context, 1).related[0] == ecrs.registry.invalidEntity, "a relation to a freed entity is cleared");
	assert(ecrs.context.store.addEntity(context) == 4, "the next entity takes the first id past the compacted ones");

	assert(compact(context), "context compacted cleanly"); // nothing freed: a no-op
	assert(context.indexTable.size == 5, "compacting with nothing freed changes nothing");
}
