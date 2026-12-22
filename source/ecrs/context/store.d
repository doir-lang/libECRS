/// The entity and component database, `Context`, and its core entity and component operations.
///
/// There is deliberately no `Entity` handle wrapping a thread-local current context: callers pass the `Context`, and an `EntityId` where relevant, to every function.
module ecrs.context.store;

static import bc.monitor;
static import bc.platform;
static import core.atomic;
static import ecrs.registry;
public import ecrs.registry : ComponentId, EntityId, invalidEntity;
static import ecrs.storage;
import ecrs.storage : add, detach, empty, finalizeBytes, get, holeCount, liveCount, owner, remove, slotCount, slotOwnersOf;
static import fp.dynarray;
import fp.dynarray : back, capacity, growToSize, pushBack, removeLast, reserveAtLeast, size, slice;
static import fp.lifecycle;
static import fp.pointer;

@nogc nothrow:


// --- public types ------------------------------------------------------------

/// Callback invoked before a component write (`addComponent`, `removeComponent`, `getForWriting`, and helpers built on them), receiving `writeObserverData`, the entity id, and the component id.
alias WriteObserver = void function(void* userData, EntityId entity, ComponentId componentId) @nogc nothrow;

/// Callback invoked whenever entities are renumbered, allowing external data structures holding entity ids to replace each `oldId` with `remap[oldId]`.
alias RemapHookFunction = void function(void* userData, const(EntityId)[] remap) @nogc nothrow;

/// The entity-component database holding one `ecrs.storage.Storage` per component type and a per-entity table mapping components to their storage slots.
/// Always construct with `create` and release with `scope(exit) free(context)`.
///
/// Supports rollbackable transactions (`beginTransaction` / `commitTransaction` / `rollbackTransaction`) with minimal journal overhead.
///
/// Multiple threads may read concurrently and mutate existing components on distinct entities.
/// Structural mutations (adding/removing entities or storages, renumbering, sorting) require exclusive access and assert if attempted inside a parallel schedule (unless wrapped in `beginExclusive` / `endExclusive`).
/// To add, set, or remove components on distinct existing entities from parallel jobs, wrap the pass in `beginConcurrentWrites` / `endConcurrentWrites` (or `ecrs.schedules.concurrentWrites`) after pre-reserving slots with `reserveConcurrentAdds`.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// *addComponent!int(context, entity) = 7;
/// assert(getComponent!int(context, entity) == 7);
/// ---
struct Context {
	/// Per-component-id storages indexed by component id.
	fp.dynarray.DynamicArray!(ecrs.storage.Storage) storages;
	/// Every entity's index list, freed entities' included.
	ecrs.storage.IndexTable indexTable; 
	/// Registered external entity-remap hooks.
	fp.dynarray.DynamicArray!RemapHook remapHooks;
	/// Freed entity ids, which `addEntity` hands out again, last freed first.
	fp.dynarray.DynamicArray!EntityId freelist;
	/// Atomic nesting depth of active parallel schedules.
	size_t parallelDepth = 0;
	/// Nesting depth of exclusive single-thread sections.
	size_t exclusiveDepth = 0;
	/// Entity count when the active transaction began.
	size_t firstNew;
	/// Synchronized rollback journal for the open transaction.
	bc.monitor.Monitor!Journal journal;
	/// If set, called before every component write this module makes or hands out: `addComponent`, `removeComponent`, `getForWriting`, and whatever is built on them (`findForWriting`, `ensureComponent`, `setComponent`, `findSingletonForWriting`).
	/// An audit sets it to assert that a writer keeps to what it may write; it must not change the store, and with concurrent writers it is called from each of their threads.
	/// Removing an entity or clearing a component does not call it.
	WriteObserver writeObserver = null;
	void* writeObserverData = null; /// Passed to `writeObserver`.
	/// Whether a rollbackable transaction is currently open.
	bool transaction = false;
	/// Whether a concurrent-writes phase is currently active.
	bool concurrent = false;
}

/// A view of the live entities of a `Context`, from `entities`, usable in a `foreach`.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityRange range = entities(context);
/// assert(!range.empty);
/// assert(range.front == invalidEntity);
/// ---
struct EntityRange {
	/// Context whose live entities are iterated.
	const(Context)* context;
	/// Current entity id cursor.
	size_t index;

	/// The range primitives, which `foreach` calls.
	///
	/// Returns: True when no live entities remain in the range.
	///
	/// Examples:
	/// ---
	/// Context context = create();
	/// scope(exit) free(context);
	/// EntityRange range = entities(context);
	/// assert(!range.empty);
	/// assert(range.front == invalidEntity);
	/// range.popFront();
	/// assert(range.empty);
	/// ---
	bool empty() const @trusted @nogc nothrow { return index >= context.indexTable.size; }
	/// Ditto
	EntityId front() const @nogc nothrow {
		assert(!empty, "front of finished entity range");

		return cast(EntityId) index;
	}
	/// Ditto
	void popFront() @nogc nothrow {
		assert(!empty, "popFront of finished entity range");

		++index;
		skipFreed(this);
	}
}


// --- lifetime and inspection -------------------------------------------------

/// A context with the invalid entity, id 0, already reserved.
/// Use it rather than `Context.init`.
/// It cannot fail: if it cannot allocate, the first `addEntity` reserves entity 0 instead.
///
/// Returns: New `Context` with `invalidEntity` (id 0) reserved.
///
/// Examples:
/// ---
/// Context context = create();
/// assert(entityCount(context) == 1);
/// free(context);
/// ---
Context create() {
	Context context;
	cast(void) reserveInvalidEntity(context);

	assert(entityCount(context) <= 1, "new context has unexpected entities");
	assert(!context.transaction, "new context has open transaction");
	assert(!context.concurrent, "new context is in concurrent writes");
	assert(validateInvariants(context), "new context violates invariants");
	return context;
}

/// Ends every component's lifetime and frees everything `self` owns, leaving it as `Context.init`.
/// An open transaction is committed first.
///
/// Params:
///   self = Context to finalize and release.
///
/// Examples:
/// ---
/// Context context = create();
/// free(context);
/// assert(entityCount(context) == 0);
/// ---
void free(ref Context self) @trusted {
	assert(!self.concurrent, "freeing context during concurrent writes");
	assert(!inParallel(self), "freeing context inside parallel schedule");
	assert(self.transaction || validateInvariants(self), "context violates invariants before free");

	{
		auto journal = bc.monitor.write(self.journal);
		if (self.transaction) {
			foreach (entry; journal.value.entries.slice)
				if (entry.kind == JournalKind.replacedComponent)
					existingStorage(self, entry.componentId).finalizeBytes(journal.value.saved.ptr + entry.saved);
		}
		fp.dynarray.free(journal.value.entries);
		fp.dynarray.free(journal.value.saved);
	}
	foreach (i; 0 .. self.storages.size)
		if (self.storages[i].elementSize != ecrs.storage.Storage.unknownSize)
			ecrs.storage.free(self.storages[i]);
	fp.dynarray.free(self.storages);
	fp.dynarray.free(self.indexTable);
	fp.dynarray.free(self.freelist);
	fp.dynarray.free(self.remapHooks);
	self = Context.init;

	assert(validateInvariants(self), "freed context violates invariants");
}

/// The storage for component `componentId`, created on first use with `elementSize`-byte elements and the hooks its type registered.
/// The pointer is valid until another storage is created.
///
/// Returns null if allocation fails, leaving `self` as it was.
///
/// Params:
///   self = Context owning the storage.
///   componentId = Registered component type identifier.
///   elementSize = Byte size of each component element.
///
/// Returns: Pointer to the component storage, or null if allocation failed.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// auto storage = getStorage(context, ecrs.registry.componentId!int(), int.sizeof);
/// assert(storage !is null);
/// assert(ecrs.storage.empty(*storage));
/// ---
ecrs.storage.Storage* getStorage(ref Context self, ComponentId componentId, size_t elementSize) @trusted {
	if (hasStorage(self, componentId)) return &self.storages[componentId];
	assert(structureFree(self), structuralChange);
	assert(!self.concurrent, concurrentStructure);
	assert(elementSize != ecrs.storage.Storage.unknownSize, "component of unknown size");

	immutable count = self.storages.size;
	if (componentId >= count) {
		if (self.storages.growToSize(componentId + 1) is null) return null;
		foreach (i; count .. componentId + 1) self.storages[i] = ecrs.storage.Storage.init;
	}
	immutable hooks = ecrs.registry.hooksOf(componentId);
	self.storages[componentId] = ecrs.storage.create(elementSize, hooks.finalizer, hooks.remapFunction);

	assert(hasStorage(self, componentId), "storage not marked present");
	assert(self.storages[componentId].elementSize == elementSize, "made storage of wrong size");
	return &self.storages[componentId];
}

/// Ditto, for a const context, which cannot create one: returns null if no entity has had the component.
/// `elementSize`, unless `Storage.unknownSize`, is checked against the storage's.
///
/// Params:
///   self = Read-only context to query.
///   componentId = Registered component type identifier.
///   elementSize = Expected byte size per element, or `Storage.unknownSize` to skip checking.
///
/// Returns: Pointer to the component storage, or null if none exists yet.
///
/// Examples:
/// ---
/// const Context context = create();
/// assert(getStorage(context, ecrs.registry.componentId!int()) is null);
/// ---
const(ecrs.storage.Storage)* getStorage(const ref Context self, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	if (!hasStorage(self, componentId)) return null;

	assert(elementSize == ecrs.storage.Storage.unknownSize || elementSize == self.storages[componentId].elementSize, "storage asked for with wrong element size");
	return &self.storages[componentId];
}

/// Ditto, for component `(T, unique)`.
/// Returns null also if `T` cannot be registered.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// const Context empty = create();
/// assert(getStorage!int(empty) is null);
/// assert(getStorage!int(context) !is null);
/// ---
template getStorage(T, size_t unique = 0) {
	ecrs.storage.Storage* getStorage(ref Context self) {
		immutable id = ecrs.registry.componentId!(T, unique)();
		return id == fp.pointer.notFound ? null : .getStorage(self, id, T.sizeof);
	}

	const(ecrs.storage.Storage)* getStorage(const ref Context self) {
		immutable id = ecrs.registry.componentId!(T, unique)();
		return id == fp.pointer.notFound ? null : .getStorage(self, id, T.sizeof);
	}
}

// wrapper: reads the storage table size
/// One past the highest component id `self` has room for, so `getStorage` over `0 .. storageCount` visits every storage it has.
///
/// Params:
///   self = Context to query.
///
/// Returns: One past the highest component id `self` has storage capacity for.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// immutable id = ecrs.registry.componentId!int();
/// assert(getStorage(context, id, int.sizeof) !is null);
/// assert(storageCount(context) > id);
/// ---
size_t storageCount(const ref Context self) @trusted {
	return self.storages.size;
}

/// `ecrs.storage.generation` of component `componentId`'s storage, or 0 if no entity has had the component.
///
/// Params:
///   self = Context to query.
///   componentId = Registered component type identifier.
///
/// Returns: Generation counter of component `componentId`'s storage, or 0 if unused.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// immutable id = ecrs.registry.componentId!int();
/// assert(generation(context, id) == 0);
/// assert(addComponent(context, addEntity(context), id) !is null);
/// assert(generation(context, id) > 0);
/// ---
size_t generation(const ref Context self, ComponentId componentId) {
	auto storage = getStorage(self, componentId);
	return storage is null ? 0 : ecrs.storage.generation(*storage);
}

/// Ditto, for component `(T, unique)`.
/// Returns 0 also if `T` cannot be registered.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// assert(generation!int(context) == 0);
/// assert(addComponent!int(context, addEntity(context)) !is null);
/// assert(generation!int(context) > 0);
/// ---
template generation(T, size_t unique = 0) {
	size_t generation(const ref Context self) {
		immutable id = ecrs.registry.componentId!(T, unique)();
		return id == fp.pointer.notFound ? 0 : .generation(self, id);
	}
}

/// Global change counter for `self`, equal to the sum of every component storage's `generation`.
/// Increments whenever any component in the store is added, removed, or accessed for writing.
///
/// Params:
///   self = Context to query.
///
/// Returns: Combined generation counter summed across all component storages.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// immutable before = generation(context);
/// assert(addComponent!int(context, addEntity(context)) !is null);
/// assert(generation(context) > before);
/// ---
size_t generation(const ref Context self) @trusted {
	size_t sum = 0;
	foreach (i; 0 .. self.storages.size)
		if (self.storages[i].elementSize != ecrs.storage.Storage.unknownSize)
			sum += ecrs.storage.generation(self.storages[i]);
	return sum;
}

/// Checks that `self`'s internal tables are consistent (outside an open transaction): every component slot's owner is a live entity pointing back to that slot, every entity index points to a slot owned by that entity, and no freed id appears twice or retains an index list.
/// Scans the entire store, so use it in tests and audits rather than hot loops.
///
/// Params:
///   self = Context to validate.
///
/// Returns: True if all entity, storage, and freelist invariants hold.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(addComponent!int(context, entity) !is null);
/// assert(validateInvariants(context));
/// ---
bool validateInvariants(const ref Context self) @trusted {
	assert(!self.transaction, notInTransaction);

	immutable entityLimit = self.indexTable.size;
	bool ok = validateHeader(self);
	{
		auto journal = bc.monitor.read(*cast(bc.monitor.Monitor!Journal*) &self.journal);
		ok = ok && journal.value.entries.size == 0 && journal.value.saved.size == 0;
	}
	foreach (ref hook; self.remapHooks.slice)
		ok = ok && hook.hook !is null;
	enum size_t stackBits = 65_536;
	ubyte[stackBits / 8] seen = 0;
	foreach (i; 0 .. self.freelist.size) {
		immutable freed = self.freelist[i];
		ok = ok && freed != invalidEntity && freed < entityLimit && self.indexTable[freed].isNull;
		if (freed < stackBits) {
			immutable mask = cast(ubyte)(1u << (freed & 7));
			ok = ok && (seen[freed >> 3] & mask) == 0;
			seen[freed >> 3] |= mask;
		} else {
			foreach (earlier; 0 .. i)
				ok = ok && self.freelist[earlier] != freed;
		}
	}
	size_t owned = 0, listed = 0;
	foreach (id; 0 .. self.storages.size) {
		if (self.storages[id].elementSize == ecrs.storage.Storage.unknownSize) continue;
		ok = ok && !self.storages[id].journaled && ecrs.storage.validateInvariants(self.storages[id]);
		foreach (hole; self.storages[id].holes.slice)
			ok = ok && hole < self.storages[id].slotCount && self.storages[id].slotOwners[hole] == invalidEntity;
		size_t storageOwned = 0;
		foreach (slot, slotOwner; self.storages[id].slotOwnersOf) {
			if (slotOwner == invalidEntity) continue;
			++owned;
			++storageOwned;
			ok = ok && slotOwner < entityLimit && self.indexTable[slotOwner].size > id && self.indexTable[slotOwner][id] == slot;
		}
		ok = ok && storageOwned == self.storages[id].liveCount;
	}
	foreach (entity; 0 .. entityLimit) {
		ok = ok && fp.dynarray.validateInvariants(self.indexTable[entity]);
		foreach (id; 0 .. self.indexTable[entity].size) {
			immutable slot = self.indexTable[entity][id];
			if (slot == ecrs.storage.Storage.absent) continue;
			++listed;
			ok = ok && id < self.storages.size && self.storages[id].elementSize != ecrs.storage.Storage.unknownSize && slot < self.storages[id].slotCount;
		}
	}
	return ok && owned == listed;
}


// --- entities ----------------------------------------------------------------

/// A new entity with no components, reusing the most recently freed id if there is one, unless a transaction is open.
///
/// Returns `invalidEntity` if allocation fails, leaving `self` as it was.
///
/// Params:
///   self = Context to add the entity to.
///
/// Returns: New live `EntityId`, or `invalidEntity` if allocation failed.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(entity == 1);
/// ---
EntityId addEntity(ref Context self) @trusted {
	assert(structureFree(self), structuralChange);
	assert(!self.concurrent, concurrentStructure);
	assert(validateHeader(self), "context header invariants violated before addEntity");

	if (self.transaction) {
		// Never a freed id: a rollback removes what the transaction added by cutting the table back to `firstNew`.
		if (self.indexTable.reserveAtLeast(self.indexTable.size + 2) is null) return invalidEntity;
		if (self.indexTable.size == 0) cast(void) reserveInvalidEntity(self); // reserved above
		immutable entity = cast(EntityId) self.indexTable.size;
		cast(void) self.indexTable.pushBack(ecrs.storage.IndexList.init); // reserved above
		assert(entity >= self.firstNew, "transaction gave out id from before it began");
		assert(entity != invalidEntity, "transaction gave out invalidEntity");
		assert(validateHeader(self), "context header invariants violated after addEntity");
		return entity;
	}
	if (self.indexTable.size == 0 && !reserveInvalidEntity(self)) return invalidEntity;
	if (self.freelist.size > 0) {
		immutable entity = *self.freelist.back;
		cast(void) self.freelist.removeLast();
		assert(entity != invalidEntity, "freed id is invalidEntity");
		assert(entity < self.indexTable.size, "freed id past table");
		assert(self.indexTable[entity].isNull, "freed entity still holds index list");
		assert(validateHeader(self), "context header invariants violated after addEntity");
		return cast(EntityId) entity;
	}
	immutable entity = cast(EntityId) self.indexTable.size;
	assert(entity < EntityId.max, "entity ids exhausted");
	if (!self.indexTable.pushBack(ecrs.storage.IndexList.init)) return invalidEntity;

	assert(validateHeader(self), "context header invariants violated after addEntity");
	return entity;
}

/// Creates `count` new live entities with consecutive ids (never reusing freed ids) and returns the first id.
/// Inside a transaction, rolling back removes all `count` entities.
///
/// Returns `invalidEntity` if allocation fails, leaving `self` as it was.
///
/// Params:
///   self = Context to add the entities to.
///   count = Number of contiguous entities to create.
///
/// Returns: First `EntityId` of the new run, or `invalidEntity` if allocation failed.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// immutable first = addEntities(context, 3);
/// assert(first == 1);
/// assert(entityCount(context) == 4);
/// ---
EntityId addEntities(ref Context self, size_t count) @trusted {
	assert(structureFree(self), structuralChange);
	assert(!self.concurrent, concurrentStructure);
	assert(validateHeader(self), "context header invariants violated before addEntities");

	if (self.indexTable.reserveAtLeast(self.indexTable.size + count + 1) is null) return invalidEntity;
	if (self.indexTable.size == 0) cast(void) reserveInvalidEntity(self); // reserved above
	immutable first = cast(EntityId) self.indexTable.size;
	assert(first != invalidEntity, "first entity is invalidEntity");
	assert(first + count <= EntityId.max, "entity ids exhausted");
	foreach (i; 0 .. count) cast(void) self.indexTable.pushBack(ecrs.storage.IndexList.init); // reserved above

	assert(self.indexTable.size == first + count, "added wrong number of entities");
	assert(validateHeader(self), "context header invariants violated after addEntities");
	return first;
}

/// Removes the live entity `entity`, which must not be `invalidEntity`, ending its components' lifetimes; its id goes on the freelist for `addEntity` to hand out again.
///
/// Returns false if allocation fails, leaving `self` as it was.
///
/// Params:
///   self = Context containing the entity.
///   entity = Entity identifier.
///
/// Returns: True on success, or false if allocation failed leaving `self` unchanged.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(removeEntity(context, entity));
/// assert(entityCount(context) == 1);
/// ---
bool removeEntity(ref Context self, EntityId entity) @trusted {
	assert(structureFree(self), structuralChange);
	assert(!self.concurrent, concurrentStructure);
	assert(validateHeader(self), "context header invariants violated before removeEntity");
	assert(entity != invalidEntity, "removing invalidEntity");
	assert(entity < self.indexTable.size, "removing entity past table");
	assert(self.freelist.size == 0 || *self.freelist.back != entity, "removing entity twice");

	if (self.freelist.reserveAtLeast(self.freelist.size + 1) is null) return false;

	auto indices = self.indexTable[entity];
	if (self.transaction) {
		size_t count = 0;
		foreach (componentId; 0 .. indices.size)
			if (indices[componentId] != ecrs.storage.Storage.absent) ++count;
		auto journal = bc.monitor.write(self.journal);
		if (!reserveJournal(journal.value, count + 1)) return false;
		// The index list stays, so a rollback can reattach the components; the commit frees it.
		foreach (componentId; 0 .. indices.size)
			if (indices[componentId] != ecrs.storage.Storage.absent)
				record(journal.value, JournalEntry(0, cast(ecrs.registry.CompactComponentId) componentId, cast(uint) self.storages[componentId].detach(componentId, self.indexTable, entity), entity, JournalKind.removedComponent));
		record(journal.value, JournalEntry(0, 0, 0, entity, JournalKind.removedEntity));
		cast(void) self.freelist.pushBack(entity); // reserved above
		assert(validateHeader(self), "context header invariants violated after removeEntity");
		return true;
	}
	foreach (componentId; 0 .. indices.size)
		if (indices[componentId] != ecrs.storage.Storage.absent)
			cast(void) self.storages[componentId].remove(componentId, self.indexTable, entity);
	fp.dynarray.free(self.indexTable[entity]);
	cast(void) self.freelist.pushBack(entity); // reserved above

	assert(*self.freelist.back == entity, "removed entity missing from freelist");
	assert(validateHeader(self), "context header invariants violated after removeEntity");
	return true;
}


/// The number of live entities, the reserved entity 0 included.
///
/// Params:
///   self = Context to query.
///
/// Returns: Number of live entities, including reserved entity 0.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// cast(void) addEntity(context);
/// assert(entityCount(context) == 2);
/// ---
size_t entityCount(const ref Context self) @trusted {
	assert(validateHeader(self), "context header invariants violated");

	return self.indexTable.size - self.freelist.size;
}

/// Every live entity of `self` in id order, the reserved entity 0 included.
///
/// Params:
///   self = Context whose live entities are iterated.
///
/// Returns: Input range yielding every live entity id in ascending order.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId added = addEntity(context);
/// size_t count = 0;
/// foreach (entity; entities(context)) ++count;
/// assert(count == 2);
/// assert(added == 1);
/// ---
EntityRange entities(const ref Context self) {
	EntityRange range = EntityRange(&self, 0);
	skipFreed(range);

	assert(range.empty || range.index == invalidEntity, "entity range skipped reserved entity");
	return range;
}


// --- components --------------------------------------------------------------

/// Whether entity `entity` has component `componentId`.
///
/// Params:
///   self = Context to query.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///
/// Returns: True if entity `entity` currently has component `componentId`.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(!hasComponent(context, entity, ecrs.registry.componentId!int()));
/// ---
bool hasComponent(const ref Context self, EntityId entity, ComponentId componentId) @trusted {
	return entity < self.indexTable.size
		&& self.indexTable[entity].size > componentId
		&& self.indexTable[entity][componentId] != ecrs.storage.Storage.absent;
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(addComponent!int(context, entity) !is null);
/// assert(hasComponent!int(context, entity));
/// ---
template hasComponent(T, size_t unique = 0) {
	bool hasComponent(const ref Context self, EntityId entity) {
		return .hasComponent(self, entity, ecrs.registry.componentId!(T, unique)());
	}
}

/// Adds component `componentId` (zero-initialized) to live entity `entity`, which must not already have it; prefer the typed `addComponent!T` overload when the type is known.
/// `elementSize` defaults to the registered size for `componentId`.
///
/// The returned pointer stays valid until the component is removed or the storage is sorted; adding other components never invalidates it.
///
/// Params:
///   self = Context containing entity `entity`.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///   elementSize = Byte size per element, or `Storage.unknownSize` to use the registered size.
///
/// Returns: A pointer to the new zero-filled component, or null if allocation fails, leaving `entity` without the component.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// int* component = cast(int*) addComponent(context, entity, ecrs.registry.componentId!int());
/// assert(component !is null);
/// assert(*component == 0);
/// ---
void* addComponent(ref Context self, EntityId entity, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) {
	assert(self.concurrent || structureFree(self), structuralChange);
	assert(!hasComponent(self, entity, componentId), "adding component entity already has");
	assert(entity != invalidEntity, "adding component to invalidEntity");
	assert(entity < self.indexTable.size, "adding component to entity past table");

	if (self.writeObserver !is null) self.writeObserver(self.writeObserverData, entity, componentId);
	immutable elementBytes = elementSize == ecrs.storage.Storage.unknownSize ? ecrs.registry.elementSizeOf(componentId) : elementSize;
	auto storage = getStorage(self, componentId, elementBytes);
	if (storage is null) return null;
	assert(!self.concurrent || storage.claimLimit != 0, unprepared);
	if (self.transaction && !journalStorage(self, *storage, componentId)) return null;
	auto added = (*storage).add(componentId, self.indexTable, entity);

	assert(added is null || hasComponent(self, entity, componentId), "added component not present on entity");
	return added;
}

/// Ditto, for component `(T, unique)`, which starts as `T.init`.
/// Returns null also if `T` cannot be registered.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// static struct Size { float width = 1, height = 2; }
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// Size* size = addComponent!Size(context, entity);
/// assert(size !is null);
/// assert(size.height == 2);
/// ---
template addComponent(T, size_t unique = 0) {
	T* addComponent(ref Context self, EntityId entity) {
		assert(self.concurrent || structureFree(self), structuralChange);
		assert(!.hasComponent!(T, unique)(self, entity), "adding component entity already has");
		assert(entity != invalidEntity, "adding component to invalidEntity");

		immutable id = ecrs.registry.componentId!(T, unique)();
		if (id == fp.pointer.notFound) return null;
		if (self.writeObserver !is null) self.writeObserver(self.writeObserverData, entity, id);
		auto storage = .getStorage!(T, unique)(self);
		if (storage is null) return null;
		assert(!self.concurrent || storage.claimLimit != 0, unprepared);
		if (self.transaction && !journalStorage(self, *storage, id)) return null;
		auto added = (*storage).add!(T, unique)(self.indexTable, entity);

		assert(added is null || .hasComponent!(T, unique)(self, entity), "added component not present on entity");
		return added;
	}
}

/// Adds bit-moveable component `(T, unique)` to the contiguous live entity run `firstEntity .. firstEntity + values.length`, writing `values[i]` to entity `firstEntity + i` in a single batch growth pass.
/// None of those entities may already have component `(T, unique)`.
/// Inside a transaction, rolling back removes all added components from the run.
///
/// Returns false if allocation fails or `T` cannot be registered, leaving the component storage unchanged.
///
/// Params:
///   T = Bit-moveable component type (`fp.lifecycle.isBitMoveable!T`).
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// immutable first = addEntities(context, 3);
/// immutable int[3] values = [4, 5, 6];
/// assert(addComponents!int(context, first, values[]));
/// assert(getComponent!int(context, first) == 4);
/// assert(getComponent!int(context, first + 2) == 6);
/// ---
template addComponents(T, size_t unique = 0) if (fp.lifecycle.isBitMoveable!T) {
	bool addComponents(ref Context self, EntityId firstEntity, const(T)[] values) @trusted {
		assert(structureFree(self), structuralChange);
		assert(!self.concurrent, concurrentStructure);
		assert(firstEntity != invalidEntity, "batch adding components starting at invalidEntity");
		assert(firstEntity + values.length <= self.indexTable.size, "batch adding components past entity table");

		if (values.length == 0) return true;
		immutable id = ecrs.registry.componentId!(T, unique)();
		if (id == fp.pointer.notFound) return false;
		if (self.writeObserver !is null) {
			foreach (i; 0 .. values.length)
				self.writeObserver(self.writeObserverData, cast(EntityId)(firstEntity + i), id);
		}
		auto storage = .getStorage!(T, unique)(self);
		if (storage is null) return false;
		if (self.transaction && !journalStorage(self, *storage, id)) return false;
		immutable added = ecrs.storage.addBatch!(T, unique)(*storage, self.indexTable, firstEntity, values);
		assert(!added || .hasComponent!(T, unique)(self, firstEntity), "batch added first component missing");
		return added;
	}
}

/// Removes component `componentId` from entity `entity` (which must have it) and finalizes it.
/// Inside a transaction, finalization and slot release are deferred until `commitTransaction` so `rollbackTransaction` can restore it.
///
/// Returns false only inside a transaction, if its journal cannot grow, leaving `entity` as it was; outside one it cannot fail.
///
/// Params:
///   self = Context containing entity `entity`.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///
/// Returns: True on success, or false if a transaction journal allocation failed.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// assert(addComponent(context, entity, id) !is null);
/// assert(removeComponent(context, entity, id));
/// assert(!hasComponent(context, entity, id));
/// ---
bool removeComponent(ref Context self, EntityId entity, ComponentId componentId) {
	assert(self.concurrent || structureFree(self), structuralChange);
	assert(hasComponent(self, entity, componentId), "removing component entity lacks");

	if (self.writeObserver !is null) self.writeObserver(self.writeObserverData, entity, componentId);
	auto storage = &existingStorage(self, componentId);
	assert(!self.concurrent || self.transaction, "concurrent writes remove components only inside a transaction");
	if (!self.transaction) return (*storage).remove(componentId, self.indexTable, entity);
	auto journal = bc.monitor.write(self.journal);
	if (!reserveJournal(journal.value, 1)) return false;
	record(journal.value, JournalEntry(0, cast(ecrs.registry.CompactComponentId) componentId, cast(uint) (*storage).detach(componentId, self.indexTable, entity), entity, JournalKind.removedComponent));

	assert(!hasComponent(self, entity, componentId), "removed component still present on entity");
	return true;
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(addComponent!int(context, entity) !is null);
/// assert(removeComponent!int(context, entity));
/// assert(!hasComponent!int(context, entity));
/// ---
template removeComponent(T, size_t unique = 0) {
	bool removeComponent(ref Context self, EntityId entity) {
		return .removeComponent(self, entity, ecrs.registry.componentId!(T, unique)());
	}
}

/// Removes component `componentId` from every entity that currently has it and finalizes each instance.
/// Inside a transaction, finalization and slot release are deferred until `commitTransaction`.
///
/// Returns false only inside a transaction, if its journal cannot grow, removing nothing; outside one it cannot fail.
///
/// Params:
///   self = Context to clear the component from.
///   componentId = Registered component type identifier.
///
/// Returns: True on success, or false if a transaction journal allocation failed.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// assert(addComponent(context, entity, id) !is null);
/// assert(clearComponent(context, id));
/// assert(!hasComponent(context, entity, id));
/// ---
bool clearComponent(ref Context self, ComponentId componentId) @trusted {
	assert(structureFree(self), structuralChange);
	assert(!self.concurrent, concurrentStructure);

	if (!hasStorage(self, componentId)) return true;
	auto storage = &self.storages[componentId];
	if (self.transaction) {
		immutable live = (*storage).liveCount;
		if (live == 0) return true;
		auto journal = bc.monitor.write(self.journal);
		if (!reserveJournal(journal.value, live)) return false;
		foreach (slot; 0 .. (*storage).slotCount) {
			immutable slotOwner = (*storage).owner(slot);
			if (slotOwner != invalidEntity)
				record(journal.value, JournalEntry(0, cast(ecrs.registry.CompactComponentId) componentId, cast(uint) (*storage).detach(componentId, self.indexTable, slotOwner), slotOwner, JournalKind.removedComponent));
		}
		assert((*storage).empty, "clearComponent left components");
		return true;
	}
	// Descending, so popping the last slot never skips an owner.
	foreach_reverse (slot; 0 .. (*storage).slotCount) {
		immutable slotOwner = (*storage).owner(slot);
		if (slotOwner != invalidEntity)
			cast(void) (*storage).remove(componentId, self.indexTable, slotOwner);
	}

	assert((*storage).empty, "clearComponent left components");
	assert(validateInvariants(self), "clearComponent broke store invariants");
	return true;
}

/// Ditto, for component `(T, unique)`.
/// Returns false also if `T` cannot be registered.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(addComponent!int(context, entity) !is null);
/// assert(clearComponent!int(context));
/// assert(!hasComponent!int(context, entity));
/// ---
template clearComponent(T, size_t unique = 0) {
	bool clearComponent(ref Context self) {
		immutable id = ecrs.registry.componentId!(T, unique)();
		return id != fp.pointer.notFound && .clearComponent(self, id);
	}
}

/// Entity `entity`'s component `componentId`, which it must have, for reading; reading counts no change.
/// `elementSize`, unless `Storage.unknownSize`, is checked against the storage's.
/// Write through `getForWriting` or `setComponent`.
///
/// Params:
///   self = Read-only context to query.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///   elementSize = Expected byte size per element, or `Storage.unknownSize` to skip checking.
///
/// Returns: Read-only pointer to entity `entity`'s component.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// void* added = addComponent(context, entity, id);
/// assert(getComponent(context, entity, id) is added);
/// ---
const(void)* getComponent(const ref Context self, EntityId entity, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	assert(validateHeader(self), "context header invariants violated");
	assert(hasComponent(self, entity, componentId), "reading component entity lacks");

	auto storage = &existingStorage(self, componentId);

	assert(elementSize == ecrs.storage.Storage.unknownSize || elementSize == storage.elementSize, "reading component as wrong type");
	assert((*storage).owner(self.indexTable[entity][componentId]) == entity, "index names slot another entity owns");
	return (*storage).get(self.indexTable[entity][componentId]);
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// *addComponent!int(context, entity) = 3;
/// assert(getComponent!int(context, entity) == 3);
/// ---
template getComponent(T, size_t unique = 0) {
	ref const(T) getComponent(const ref Context self, EntityId entity) @trusted {
		return *cast(const(T)*) .getComponent(self, entity, ecrs.registry.componentId!(T, unique)(), T.sizeof);
	}
}

/// Entity `entity`'s component `componentId`, or null if `entity` lacks it, for reading; reading counts no change.
/// `elementSize`, unless `Storage.unknownSize`, is checked against the storage's.
/// The address is stable on the terms `addComponent` gives.
///
/// Params:
///   self = Read-only context to query.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///   elementSize = Expected byte size per element, or `Storage.unknownSize` to skip checking.
///
/// Returns: Read-only pointer to entity `entity`'s component, or null if absent.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// assert(findComponent(context, entity, id) is null);
/// void* added = addComponent(context, entity, id);
/// assert(findComponent(context, entity, id) is added);
/// ---
const(void)* findComponent(const ref Context self, EntityId entity, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	if (!hasComponent(self, entity, componentId)) return null;
	return getComponent(self, entity, componentId, elementSize);
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(findComponent!int(context, entity) is null);
/// *addComponent!int(context, entity) = 3;
/// if (auto component = findComponent!int(context, entity)) assert(*component == 3);
/// ---
template findComponent(T, size_t unique = 0) {
	const(T)* findComponent(const ref Context self, EntityId entity) @trusted {
		return cast(const(T)*) .findComponent(self, entity, ecrs.registry.componentId!(T, unique)(), T.sizeof);
	}
}

/// Entity `entity`'s component `componentId`, which it must have, for writing in place: counts a change in its storage, so `untilStable` and `whenChanged` see it.
/// Inside a transaction an in-place write is not journaled, so a rollback keeps a write to a component that predates the transaction; replace such a component with `setComponent`, which is journaled.
/// `elementSize`, unless `Storage.unknownSize`, is checked against the storage's.
///
/// Params:
///   self = Context containing entity `entity`.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///   elementSize = Expected byte size per element, or `Storage.unknownSize` to skip checking.
///
/// Returns: A pointer to the component, valid until it is removed or its storage is sorted.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// void* added = addComponent(context, entity, id);
/// assert(getForWriting(context, entity, id) is added);
/// ---
void* getForWriting(ref Context self, EntityId entity, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	assert(validateHeader(self), "context header invariants violated");
	assert(hasComponent(self, entity, componentId), "writing component entity lacks");

	auto storage = &existingStorage(self, componentId);
	assert(elementSize == ecrs.storage.Storage.unknownSize || elementSize == storage.elementSize, "writing component as wrong type");
	assert((*storage).owner(self.indexTable[entity][componentId]) == entity, "index names slot another entity owns");
	if (self.writeObserver !is null) self.writeObserver(self.writeObserverData, entity, componentId);
	return ecrs.storage.getForWriting(*storage, self.indexTable[entity][componentId]);
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// *addComponent!int(context, entity) = 3;
/// getForWriting!int(context, entity) += 1;
/// assert(getComponent!int(context, entity) == 4);
/// ---
template getForWriting(T, size_t unique = 0) {
	ref T getForWriting(ref Context self, EntityId entity) @trusted {
		return *cast(T*) .getForWriting(self, entity, ecrs.registry.componentId!(T, unique)(), T.sizeof);
	}
}

/// Entity `entity`'s component `componentId`, or null if `entity` lacks it, for writing in place, on the terms `getForWriting` gives.
///
/// Params:
///   self = Context containing entity `entity`.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///   elementSize = Expected byte size per element, or `Storage.unknownSize` to skip checking.
///
/// Returns: A pointer to the component, or null if `entity` lacks it.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// assert(findForWriting(context, entity, id) is null);
/// void* added = addComponent(context, entity, id);
/// assert(findForWriting(context, entity, id) is added);
/// ---
void* findForWriting(ref Context self, EntityId entity, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	if (!hasComponent(self, entity, componentId)) return null;
	return getForWriting(self, entity, componentId, elementSize);
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(findForWriting!int(context, entity) is null);
/// *addComponent!int(context, entity) = 3;
/// if (auto component = findForWriting!int(context, entity)) *component = 4;
/// assert(getComponent!int(context, entity) == 4);
/// ---
template findForWriting(T, size_t unique = 0) {
	T* findForWriting(ref Context self, EntityId entity) @trusted {
		return cast(T*) .findForWriting(self, entity, ecrs.registry.componentId!(T, unique)(), T.sizeof);
	}
}

/// Entity `entity`'s component `componentId` for writing, as `findForWriting` gives it, added as `addComponent` would if `entity` lacks it.
///
/// Params:
///   self = Context containing entity `entity`.
///   entity = Entity identifier.
///   componentId = Registered component type identifier.
///   elementSize = Byte size per element, or `Storage.unknownSize` to use the registered size.
///
/// Returns: A pointer to the component, or null if adding fails, leaving `entity` without the component.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// immutable id = ecrs.registry.componentId!int();
/// void* component = ensureComponent(context, entity, id);
/// assert(component !is null);
/// assert(ensureComponent(context, entity, id) is component);
/// ---
void* ensureComponent(ref Context self, EntityId entity, ComponentId componentId, size_t elementSize = ecrs.storage.Storage.unknownSize) {
	if (auto existing = findForWriting(self, entity, componentId, elementSize)) return existing;
	auto added = addComponent(self, entity, componentId, elementSize);

	assert(added is null || hasComponent(self, entity, componentId), "ensured component not present on entity");
	return added;
}

/// Ditto, for component `(T, unique)`.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// int* component = ensureComponent!int(context, entity);
/// assert(component !is null);
/// assert(ensureComponent!int(context, entity) is component);
/// ---
template ensureComponent(T, size_t unique = 0) {
	T* ensureComponent(ref Context self, EntityId entity) {
		if (auto existing = .findForWriting!(T, unique)(self, entity)) return existing;
		return .addComponent!(T, unique)(self, entity);
	}
}

/// Assigns `value` to component `(T, unique)` on entity `entity`, adding the component if absent or replacing and finalizing the existing value if present.
/// Inside a transaction, the replaced value is saved in the journal until `commitTransaction` so `rollbackTransaction` can restore it.
/// Takes ownership of `value` and preserves the component's memory address when replacing.
///
/// Returns false if allocation fails, leaving `entity` as it was and ending `value`'s lifetime.
///
/// Params:
///   T = Component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// EntityId entity = addEntity(context);
/// assert(setComponent!int(context, entity, 1));
/// const(int)* component = &getComponent!int(context, entity);
/// assert(setComponent!int(context, entity, 2));
/// assert(&getComponent!int(context, entity) is component);
/// assert(*component == 2);
/// ---
template setComponent(T, size_t unique = 0) {
	bool setComponent(ref Context self, EntityId entity, T value) @trusted {
		auto existing = .findForWriting!(T, unique)(self, entity);
		if (existing is null) {
			auto added = .addComponent!(T, unique)(self, entity);
			if (added is null) {
				fp.lifecycle.endLifetime(value);
				return false;
			}
			fp.lifecycle.moveInto(*added, value);
			return true;
		}
		// An entity the transaction added goes whole on a rollback, so its old value need not be kept for one.
		if (!self.transaction || entity >= self.firstNew) {
			fp.lifecycle.moveInto(*existing, value);
			return true;
		}
		immutable id = ecrs.registry.componentId!(T, unique)();
		auto journal = bc.monitor.write(self.journal);
		auto saved = &journal.value.saved;
		immutable offset = ((*saved).size + savedAlignment - 1) / savedAlignment * savedAlignment;
		if (!reserveJournal(journal.value, 1) || (*saved).reserveAtLeast(offset + T.sizeof) is null || (*saved).growToSize(offset + T.sizeof) is null) {
			fp.lifecycle.endLifetime(value);
			return false;
		}
		assert(offset % savedAlignment == 0, "saved value misaligned");
		assert(offset + T.sizeof <= (*saved).size, "saved value past buffer");
		record(journal.value, JournalEntry(offset, cast(ecrs.registry.CompactComponentId) id, self.indexTable[entity][id], entity, JournalKind.replacedComponent));
		fp.lifecycle.copy((*saved)[offset .. offset + T.sizeof], (cast(const(ubyte)*) existing)[0 .. T.sizeof]);
		fp.lifecycle.fill((cast(ubyte*) existing)[0 .. T.sizeof], 0);
		fp.lifecycle.moveInto(*existing, value);
		return true;
	}
}

/// Creates a dedicated entity holding a new singleton component `(T, unique)` and returns a writable pointer to it.
/// Use `findSingleton` or `findSingletonForWriting` to retrieve it later.
///
/// Returns null if allocation fails, having removed the new entity again, or, if that too was refused, left it empty.
///
/// Params:
///   T = Singleton component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// int* state = addSingleton!int(context);
/// assert(state !is null);
/// assert(*state == 0);
/// assert(findSingleton!int(context) is state);
/// ---
template addSingleton(T, size_t unique = 0) {
	T* addSingleton(ref Context self) {
		assert(findSingleton!(T, unique)(self) is null, "adding second singleton of one type");

		immutable holder = addEntity(self);
		if (holder == invalidEntity) return null;
		auto component = .addComponent!(T, unique)(self, holder);
		// If even the removal is refused, an empty entity remains that nothing reaches.
		if (component is null) cast(void) removeEntity(self, holder);
		return component;
	}
}

/// Returns a read-only pointer to the singleton component `(T, unique)` (a component stored on a single entity for store-wide state), or `null` if no entity has it.
/// Safe to call concurrently from multiple threads because it reads through a `const` context and never creates storage.
/// If multiple entities hold `(T, unique)`, returns the first one in slot order.
///
/// Params:
///   T = Singleton component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// assert(findSingleton!int(context) is null);
/// *addSingleton!int(context) = 4;
/// assert(*findSingleton!int(context) == 4);
/// ---
template findSingleton(T, size_t unique = 0) {
	const(T)* findSingleton(const ref Context self) @trusted {
		auto storage = getStorage(self, ecrs.registry.componentId!(T, unique)());
		if (storage is null) return null;
		foreach (slot; 0 .. (*storage).slotCount)
			if ((*storage).owner(slot) != invalidEntity) return &(*storage).get!T(slot);
		return null;
	}
}

/// Returns a writable pointer to the singleton component `(T, unique)`, or `null` if no entity holds it.
/// Never creates new storage, and follows the same write-observer and transaction rules as `getForWriting`.
///
/// Params:
///   T = Singleton component type.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// assert(findSingletonForWriting!int(context) is null);
/// cast(void) addSingleton!int(context);
/// *findSingletonForWriting!int(context) = 5;
/// assert(*findSingleton!int(context) == 5);
/// ---
template findSingletonForWriting(T, size_t unique = 0) {
	T* findSingletonForWriting(ref Context self) @trusted {
		auto storage = cast(ecrs.storage.Storage*) getStorage(*cast(const(Context)*) &self, ecrs.registry.componentId!(T, unique)());
		if (storage is null) return null;
		foreach (slot; 0 .. (*storage).slotCount)
			if ((*storage).owner(slot) != invalidEntity) {
				if (self.writeObserver !is null) self.writeObserver(self.writeObserverData, (*storage).owner(slot), ecrs.registry.componentId!(T, unique)());
				return &ecrs.storage.getForWriting!T(*storage, slot);
			}
		return null;
	}
}


// --- concurrency guards ------------------------------------------------------

/// Marks `self` as exclusively held by the calling thread until `endExclusive`, temporarily allowing structural changes even inside an `ecrs.schedules` parallel combinator.
/// The caller must guarantee that no other thread is reading or writing `self` during this section (for example, via a stop-the-world barrier).
/// Calls may nest, though a `beginConcurrentWrites` phase still forbids adding or removing entities and storages.
///
/// Params:
///   self = Context entering an exclusive stop-the-world section.
///
/// Examples:
/// ---
/// Context context = create();
/// scope(exit) free(context);
/// beginExclusive(context);
/// assert(inExclusive(context));
/// assert(addEntity(context) != invalidEntity);
/// endExclusive(context);
/// assert(!inExclusive(context));
/// ---
void beginExclusive(ref Context self) {
	assert(self.exclusiveDepth < size_t.max, "exclusive depth would wrap");

	++self.exclusiveDepth;

	assert(structureFree(self), "exclusive hold must allow structural changes");
}

/// Ditto
///
/// Params:
///   self = Context leaving the exclusive section.
void endExclusive(ref Context self) {
	assert(self.exclusiveDepth > 0, "endExclusive without beginExclusive");

	--self.exclusiveDepth;
}

// wrapper: reads the exclusive hold depth
/// Whether a `beginExclusive` on `self` is still open.
///
/// Params:
///   self = Context to query.
///
/// Returns: True if a `beginExclusive` section is currently open on `self`.
///
/// Examples:
/// ---
/// Context context = create();
/// assert(!inExclusive(context));
/// free(context);
/// ---
bool inExclusive(const ref Context self) {
	return self.exclusiveDepth != 0;
}


/// Whether an `ecrs.schedules` parallel combinator is running on `self`.
///
/// Params:
///   self = Context to query.
///
/// Returns: True if an `ecrs.schedules` parallel combinator is active on `self`.
///
/// Examples:
/// ---
/// Context context = create();
/// assert(!inParallel(context));
/// free(context);
/// ---
bool inParallel(const ref Context self) @trusted {
	return core.atomic.atomicLoad(bc.platform.asShared(self.parallelDepth)) != 0;
}


// --- package helpers ---------------------------------------------------------

/// A registered external remap callback and its context pointer.
package(ecrs.context) struct RemapHook {
	RemapHookFunction hook; /// The callback.
	void* userData; /// The pointer passed back to `hook`.
}

/// The kind of undoable step recorded in a transaction journal.
package(ecrs.context) enum JournalKind : ubyte { touchedStorage, removedEntity, removedComponent, replacedComponent }

/// One undoable step of a transaction; `saved` is the offset of a replaced component's old bytes in `Journal.saved`.
/// Additions are not journaled one by one: a storage's first is a `touchedStorage` holding its size in `slot` and its hole count in `saved`, and new entities are those past `Context.firstNew`.
package(ecrs.context) struct JournalEntry {
	size_t saved; /// The offset of the old bytes in `Journal.saved`, or a `touchedStorage`'s hole count.
	ecrs.registry.CompactComponentId componentId; /// The component the step touched.
	uint slot; /// The slot the step touched, or a `touchedStorage`'s slot count.
	EntityId entity; /// The entity the step touched.
	JournalKind kind; /// What the step did.
}

/// A transaction's undo log; `Context` keeps it in a monitor, the one lock concurrent writers share.
package(ecrs.context) struct Journal {
	fp.dynarray.DynamicArray!JournalEntry entries; /// The steps, oldest first.
	fp.dynarray.DynamicArray!ubyte saved; /// Replaced components' old bytes, each at an offset aligned to `savedAlignment`.
}

// wrapper: names the parallel bookkeeping the schedules keep
/// Marks `self` as inside a parallel combinator until the matching `exitParallel`.
///
/// Examples:
/// ---
/// Context context = create();
/// enterParallel(context);
/// assert(inParallel(context));
/// exitParallel(context);
/// assert(!inParallel(context));
/// free(context);
/// ---
package(ecrs) void enterParallel(ref Context self) @trusted {
	immutable depth = core.atomic.atomicOp!"+="(bc.platform.asShared(self.parallelDepth), 1);

	assert(depth > 0, "parallel depth wrapped");
}

// wrapper: names the parallel bookkeeping the schedules keep
/// Ditto
package(ecrs) void exitParallel(ref Context self) @trusted {
	assert(core.atomic.atomicLoad(bc.platform.asShared(self.parallelDepth)) > 0, "leaving parallel schedule that did not begin");

	core.atomic.atomicOp!"-="(bc.platform.asShared(self.parallelDepth), 1);
}

/// Alignment of saved component payloads in `Journal.saved`.
package(ecrs.context) enum size_t savedAlignment = 16;

/// Shared assert messages for concurrency and transaction guards.
package(ecrs.context) enum string structuralChange = "structural change inside parallel schedule; make it after the pass, or between beginExclusive and endExclusive";
/// Ditto
package(ecrs.context) enum string concurrentStructure = "entity or storage added or removed during concurrent writes; make it before beginConcurrentWrites";
/// Ditto
package(ecrs.context) enum string unprepared = "concurrent addition to storage reserveConcurrentAdds did not prepare";
/// Ditto
package(ecrs.context) enum string notInTransaction = "renumbering or sorting inside transaction; commit or roll it back first";

/// Cheap O(1) structural check for hot read and write boundaries.
package(ecrs.context) bool validateHeader(const ref Context self) @trusted {
	return fp.dynarray.validateInvariants(self.storages)
		&& fp.dynarray.validateInvariants(self.indexTable)
		&& fp.dynarray.validateInvariants(self.freelist)
		&& fp.dynarray.validateInvariants(self.remapHooks)
		&& self.freelist.size <= self.indexTable.size
		&& (self.indexTable.size == 0 || self.indexTable[invalidEntity].isNull)
		&& (!self.transaction || self.firstNew <= self.indexTable.size);
}

/// Whether a structural change may happen now: outside parallel combinators, or inside an exclusive hold.
package(ecrs.context) bool structureFree(const ref Context self) {
	return self.exclusiveDepth != 0 || !inParallel(self);
}

/// Returns a reference to the existing storage for `componentId`.
package(ecrs.context) ref ecrs.storage.Storage existingStorage(ref Context self, ComponentId componentId) @trusted {
	assert(self.storages.size > componentId, "storage past those made");
	assert(self.storages[componentId].elementSize != ecrs.storage.Storage.unknownSize, "storage never made");

	return self.storages[componentId];
}
/// Ditto
package(ecrs.context) ref const(ecrs.storage.Storage) existingStorage(const ref Context self, ComponentId componentId) @trusted {
	assert(self.storages.size > componentId, "storage past those made");
	assert(self.storages[componentId].elementSize != ecrs.storage.Storage.unknownSize, "storage never made");

	return self.storages[componentId];
}

/// Whether `self` has a created storage for `componentId`.
package(ecrs.context) bool hasStorage(const ref Context self, ComponentId componentId) @trusted {
	return componentId < self.storages.size
		&& self.storages[componentId].elementSize != ecrs.storage.Storage.unknownSize;
}

/// Reserves room for `count` more entries in `journal`.
package(ecrs.context) bool reserveJournal(ref Journal journal, size_t count) @trusted {
	assert(count > 0, "reserving room for no journal entries");

	immutable reserved = journal.entries.reserveAtLeast(journal.entries.size + count) !is null;

	assert(!reserved || journal.entries.capacity >= journal.entries.size + count, "reserved too little journal");
	return reserved;
}

/// Appends an entry to `journal`; the caller has reserved room for it with `reserveJournal`.
package(ecrs.context) void record(ref Journal journal, JournalEntry entry) @trusted {
	assert(journal.entries.capacity > journal.entries.size, "journal entry recorded without reserved room");

	immutable recorded = journal.entries.pushBack(entry);

	assert(recorded, "journal entry refused despite reserved room");
}

/// Before the transaction's first `add` to `storage`, records where a rollback restores it.
package(ecrs.context) bool journalStorage(ref Context self, ref ecrs.storage.Storage storage, ComponentId componentId) @trusted {
	assert(self.transaction, "journalling storage outside transaction");

	if (storage.journaled) return true;
	auto journal = bc.monitor.write(self.journal);
	if (!reserveJournal(journal.value, 1)) return false;
	record(journal.value, JournalEntry(storage.holeCount, cast(ecrs.registry.CompactComponentId) componentId, cast(uint) storage.slotCount, invalidEntity, JournalKind.touchedStorage));
	storage.journaled = true;
	return true;
}


// --- helpers -----------------------------------------------------------------

private bool freelistContains(const fp.dynarray.DynamicArray!EntityId freelist, size_t value) @trusted {
	foreach (i; 0 .. freelist.size)
		if (freelist[i] == value) return true;
	return false;
}

// Whether `index` is a freed id.
// A freed entity holds no component, so only an entity without any needs the freelist scan, keeping iteration linear.
private bool isFreed(ref const Context self, size_t index) @trusted {
	assert(index < self.indexTable.size, "freed test past the entity table");

	const indices = self.indexTable[index];
	foreach (componentId; 0 .. indices.size)
		if (indices[componentId] != ecrs.storage.Storage.absent) return false;
	return freelistContains(self.freelist, index);
}

private void skipFreed(ref EntityRange range) @trusted {
	assert(range.context !is null, "entity range over no context");

	while (!range.empty && isFreed(*range.context, range.index))
		++range.index;

	assert(range.empty || !isFreed(*range.context, range.index), "entity range stopped on freed entity");
}

private bool reserveInvalidEntity(ref Context self) @trusted {
	assert(self.indexTable.size == invalidEntity, "invalid entity reserved after others");

	immutable reserved = self.indexTable.pushBack(ecrs.storage.IndexList.init);

	assert(!reserved || self.indexTable.size == invalidEntity + 1, "reserving invalid entity made wrong entity count");
	return reserved;
}


@system unittest {
	// Entities: creation, the reserved entity 0, freelist reuse and iteration.
	static import ecrs.context.transaction;

	auto context = create();
	scope(exit) free(context);
	assert(entityCount(context) == 1, "a new context holds only the reserved entity 0");

	EntityId first = addEntity(context);
	immutable EntityId second = addEntity(context);
	size_t count = 0;
	foreach (entity; entities(context)) ++count;
	assert(count == 3, "iteration visits entity 0 and the two added");

	assert(removeEntity(context, first), "entity was removed");
	count = 0;
	foreach (entity; entities(context)) {
		assert(entity != first, "iteration skips the removed entity");
		++count;
	}
	assert(count == 2, "iteration visits the live entities");
	assert(entityCount(context) == 2, "entityCount agrees with iteration");
	assert(addEntity(context) == first, "the freelist hands back the removed id");

	// A transaction leaves a removed entity its index list, every entry absent, and iteration still skips it.
	struct Mark { int value; }
	assert(addComponent!Mark(context, second) !is null, "component was added");
	ecrs.context.transaction.beginTransaction(context);
	assert(removeEntity(context, second), "entity was removed inside a transaction");
	foreach (entity; entities(context)) assert(entity != second, "iteration skips an entity removed in a transaction");
	ecrs.context.transaction.rollbackTransaction(context);
	count = 0;
	foreach (entity; entities(context)) ++count;
	assert(count == 3, "iteration visits the entity a rollback brought back");

	// A context whose creation could not allocate reserves entity 0 on first use.
	Context empty;
	scope(exit) free(empty);
	assert(entityCount(empty) == 0, "a context that never allocated holds no entities");
	assert(addEntity(empty) == 1, "the first addEntity reserves entity 0 and returns 1");
	assert(entityCount(empty) == 2, "entity 0 and the new entity are live");
}

@system unittest {
	// Components through the typed forms.
	struct Size { float width = 0, height = 0; }
	struct Counter { int value; }

	auto context = create();
	scope(exit) free(context);

	EntityId first = addEntity(context);
	*addComponent!Size(context, first) = Size(1, 2);
	EntityId second = addEntity(context);
	*addComponent!Size(context, second) = Size(3, 4);
	EntityId third = addEntity(context);
	*addComponent!Size(context, third) = Size(5, 6);
	assert(entityCount(context) == 4, "entity 0 and three added entities are live");
	assert(hasComponent!Size(context, first), "entity has component");

	assert(removeEntity(context, second), "entity was removed");
	assert(entityCount(context) == 3, "removing an entity drops the live count");

	size_t seen = 0;
	float widthTotal = 0;
	foreach (entity; entities(context))
		if (hasComponent!Size(context, entity)) {
			widthTotal += getComponent!Size(context, entity).width;
			++seen;
		}
	assert(seen == 2, "two live entities hold a Size");
	assert(widthTotal == 1 + 5, "iteration reads the live entities' components");

	assert(!hasComponent!Counter(context, first), "entity does not have component");
	assert(findComponent!Counter(context, first) is null, "missing component lookup returns null");
	assert(findComponent!Counter(context, invalidEntity) is null, "missing component lookup returns null");
	assert(findComponent!Size(context, first) is &getComponent!Size(context, first), "findComponent and getComponent name the same component");
	const(Context)* view = &context;
	assert(findComponent!Size(*view, third).width == 5, "a const context finds the component");
	auto counter = ensureComponent!Counter(context, first);
	counter.value = 5;
	assert(ensureComponent!Counter(context, first) is counter, "ensureComponent returns the existing component");
	assert(getComponent!Counter(context, first).value == 5, "the component keeps the value written through ensureComponent");
	assert(removeComponent!Counter(context, first), "component was removed");
	assert(!hasComponent!Counter(context, first), "entity does not have component");
	assert(findComponent!Counter(context, first) is null, "missing component lookup returns null");
}

@system unittest {
	// Components through the runtime-id forms.
	struct Flag { int value; }

	auto context = create();
	scope(exit) free(context);

	EntityId entity = addEntity(context);
	immutable id = ecrs.registry.componentId!Flag();

	assert(!hasComponent(context, entity, id), "entity does not have component");
	assert(findComponent(context, entity, id) is null, "missing component lookup returns null");
	auto component = ensureComponent(context, entity, id);
	(cast(Flag*) component).value = 42;
	assert(hasComponent(context, entity, id), "entity has component");
	assert(ensureComponent(context, entity, id) is component, "ensureComponent returns the existing component");
	assert((cast(Flag*) getComponent(context, entity, id)).value == 42, "getComponent reads the value written through ensureComponent");
	assert(findComponent(context, entity, id, Flag.sizeof) is component, "findComponent with an element size finds the component");
	assert(findComponent(*cast(const(Context)*) &context, entity, id) is component, "a const context finds the component");

	assert(removeComponent(context, entity, id), "component was removed");
	assert(!hasComponent(context, entity, id), "entity does not have component");
	const zeroed = addComponent(context, entity, id, Flag.sizeof);
	assert((cast(Flag*) zeroed).value == 0, "a new component starts zeroed");

	const(Context)* constContext = &context;
	assert(getStorage(*constContext, id, Flag.sizeof) !is null, "a used component has a storage");
	assert(getStorage!(Flag, 1)(*constContext) is null, "unused component has no storage");

	// clearComponent empties one storage, past a hole, and leaves other components alone; generation advances.
	struct Other { int value; }
	assert(generation!Other(context) == 0, "storage generation stayed unchanged");
	assert(clearComponent!Other(context), "component storage cleared"); // no storage yet: nothing to clear
	EntityId[4] marked;
	foreach (ref markedEntity; marked) {
		markedEntity = addEntity(context);
		assert(addComponent(context, markedEntity, id) !is null, "Flag added");
		assert(addComponent!Other(context, markedEntity) !is null, "Other added");
	}
	assert(removeComponent(context, marked[1], id), "component was removed");
	immutable before = generation(context, id), whole = generation(context);
	assert(clearComponent(context, id), "component storage cleared");
	assert(generation(context, id) > before, "clearing advances the storage's generation");
	assert(generation(context) > whole, "clearing advances the context's generation");
	assert(ecrs.storage.empty(*getStorage(*constContext, id)), "storage is empty");
	foreach (markedEntity; marked) {
		assert(!hasComponent(context, markedEntity, id), "clearing removed every Flag");
		assert(hasComponent!Other(context, markedEntity), "clearing left the Other components");
	}

	// The whole context's generation moves with any one storage's, and holds still under const access.
	immutable settled = generation(context);
	cast(void) getComponent!Other(*constContext, marked[0]);
	assert(generation(context) == settled, "storage generation stayed unchanged");
	++getForWriting!Other(context, marked[0]).value;
	assert(generation(context) > settled, "storage generation advanced after mutation");
}

@system unittest {
	// Lifetimes end once per component, whichever way it goes: removeComponent, removeEntity, or free for what is left.
	static struct Owned {
		int value;
		__gshared int finalized;
		void finalize() @nogc nothrow {
			if (value != 0) ++finalized;
			value = 0;
		}
	}
	Owned.finalized = 0;
	{
		auto context = create();
		scope(exit) free(context);

		EntityId first = addEntity(context);
		EntityId second = addEntity(context);
		EntityId third = addEntity(context);
		addComponent!Owned(context, first).value = 1;
		addComponent!Owned(context, second).value = 1;
		addComponent!Owned(context, third).value = 1;

		assert(removeComponent!Owned(context, first), "component was removed");
		assert(Owned.finalized == 1, "removeComponent ends the component's lifetime");
		assert(removeEntity(context, second), "entity was removed");
		assert(Owned.finalized == 2, "removeEntity ends its component's lifetime");
	}
	assert(Owned.finalized == 3, "free ends the remaining lifetime");
}

@system unittest {
	// A component's address survives more of its type, new component types relocating the storage table, and other removals.
	struct Payload { int value; }
	struct LateA { int value; }
	struct LateB { long value; }

	auto context = create();
	scope(exit) free(context);

	EntityId first = addEntity(context);
	Payload* held = addComponent!Payload(context, first);
	held.value = 7;

	foreach (i; 0 .. 3000) {
		EntityId entity = addEntity(context);
		addComponent!Payload(context, entity).value = i;
		if (i == 1000) assert(addComponent!LateA(context, entity) !is null, "component was added");
		if (i == 2000) assert(addComponent!LateB(context, entity) !is null, "component was added");
		if (i % 3 == 0) assert(removeComponent!Payload(context, entity), "other Payload removed");
	}
	assert(&getComponent!Payload(context, first) is held, "the component did not move");
	assert(held.value == 7, "the component keeps its value");
}

@system unittest {
	// Reads count no change; writes through getForWriting, findForWriting, ensureComponent and setComponent each do.
	Context context = create();
	scope(exit) free(context);
	immutable entity = addEntity(context);
	*addComponent!int(context, entity) = 1;
	immutable id = ecrs.registry.componentId!int();
	auto before = generation(context, id);
	assert(getComponent!int(context, entity) == 1, "getComponent reads the value");
	assert(*findComponent!int(context, entity) == 1, "findComponent reads the value");
	assert(findComponent!short(context, entity) is null, "a missing component is not found");
	assert(generation(context, id) == before, "storage generation stayed unchanged");
	static assert(!__traits(compiles, getComponent!int(context, entity) = 2), "getComponent returns read-only reference");
	getForWriting!int(context, entity) = 2;
	assert(generation(context, id) > before, "storage generation advanced after mutation");
	before = generation(context, id);
	*findForWriting!int(context, entity) = 3;
	assert(generation(context, id) > before, "storage generation advanced after mutation");
	before = generation(context, id);
	*ensureComponent!int(context, entity) = 4;
	assert(generation(context, id) > before, "storage generation advanced after mutation");
	before = generation(context, id);
	assert(setComponent!int(context, entity, 5), "setComponent wrote the component");
	assert(generation(context, id) > before, "setComponent advances the generation");
	assert(getComponent!int(context, entity) == 5, "setComponent stored the value");

	// The write observer hears each write and its component before it happens, and no read.
	static struct Heard { size_t writes; EntityId entity; ComponentId component; }
	static void hear(void* data, EntityId entity, ComponentId component) @nogc nothrow {
		auto heard = cast(Heard*) data;
		++heard.writes;
		heard.entity = entity;
		heard.component = component;
	}
	Heard heard;
	heard.writes = 0;
	context.writeObserver = &hear;
	context.writeObserverData = &heard;
	assert(getComponent!int(context, entity) == 5, "getComponent reads the value");
	assert(findComponent!short(context, entity) is null, "a missing component is not found");
	assert(findForWriting!short(context, entity) is null, "a missing component is not found for writing");
	assert(heard.writes == 0, "reads and misses are not heard as writes");
	getForWriting!int(context, entity) = 6;
	assert(heard.writes == 1, "getForWriting is heard once");
	assert(heard.entity == entity, "the observer hears the written entity");
	assert(heard.component == id, "the observer hears the written component");
	*findForWriting!int(context, entity) = 7;
	*ensureComponent!int(context, entity) = 8;
	assert(setComponent!int(context, entity, 9), "setComponent wrote the int");
	assert(heard.writes == 4, "findForWriting, ensureComponent and setComponent are each heard");
	assert(setComponent!short(context, entity, 1), "setComponent added a short");
	assert(heard.writes == 5, "adding through setComponent is heard");
	assert(heard.component == ecrs.registry.componentId!short(), "the observer hears the added component");
	assert(*ensureComponent!byte(context, entity) == 0, "ensureComponent adds a zeroed component");
	assert(heard.writes == 6, "adding through ensureComponent is heard");
	assert(removeComponent!short(context, entity), "short removed");
	assert(removeComponent!byte(context, entity), "byte removed");
	assert(heard.writes == 8, "each removal is heard");
	context.writeObserver = null;
	assert(setComponent!int(context, entity, 5), "setComponent wrote the int");
	assert(heard.writes == 8, "a removed observer hears nothing");

	// A singleton likewise: found for reading it counts nothing, found for writing it counts the write.
	assert(findSingletonForWriting!long(context) is null, "an absent singleton is not found for writing");
	assert(addSingleton!long(context) !is null, "singleton added");
	immutable singleton = ecrs.registry.componentId!long();
	before = generation(context, singleton);
	assert(*findSingleton!long(context) == 0, "a new singleton starts zeroed");
	assert(generation(context, singleton) == before, "reading a singleton does not advance the generation");
	context.writeObserver = &hear;
	*findSingletonForWriting!long(context) = 6;
	context.writeObserver = null;
	assert(heard.writes == 9, "writing a singleton is heard");
	assert(heard.component == singleton, "the observer hears the singleton's component");
	assert(generation(context, singleton) > before, "writing a singleton advances the generation");
	assert(*findSingleton!long(context) == 6, "the singleton keeps the written value");
	// Once its entity loses it, the storage stays but holds no singleton.
	auto storage = getStorage(context, singleton);
	EntityId holder = invalidEntity;
	foreach (slot; 0 .. ecrs.storage.slotCount(*storage))
		if (ecrs.storage.owner(*storage, slot) != invalidEntity) holder = ecrs.storage.owner(*storage, slot);
	assert(holder != invalidEntity, "some entity holds the singleton");
	assert(removeComponent!long(context, holder), "the singleton removed from its holder");
	assert(getStorage(context, singleton) !is null, "the singleton's storage remains");
	assert(findSingleton!long(context) is null, "no singleton is found after removal");
	assert(findSingletonForWriting!long(context) is null, "no singleton is found for writing after removal");
}

@system unittest {
	// addComponents populates a contiguous entity run in one pass, notifies writeObserver, and rolls back cleanly inside a transaction.
	static import ecrs.context.transaction;
	Context context = create();
	scope(exit) free(context);

	immutable first = addEntities(context, 4);
	assert(first != invalidEntity, "entities added");
	assert(addComponents!int(context, first, null), "empty batch succeeds");

	struct Counter { size_t writes; }
	static void countWrite(void* data, EntityId, ComponentId) @nogc nothrow {
		++(cast(Counter*) data).writes;
	}
	Counter counter;
	counter.writes = 0;
	context.writeObserver = &countWrite;
	context.writeObserverData = &counter;

	immutable int[4] values = [10, 20, 30, 40];
	assert(addComponents!int(context, first, values[]), "batch addComponents succeeds");
	assert(counter.writes == 4, "writeObserver notified once per entity in batch");
	foreach (i; 0 .. 4)
		assert(getComponent!int(context, cast(EntityId)(first + i)) == values[i], "each entity received its batch value");
	context.writeObserver = null;

	// Transaction rollback undoes the whole batch.
	immutable secondRun = addEntities(context, 3);
	ecrs.context.transaction.beginTransaction(context);
	immutable short[3] shorts = [1, 2, 3];
	assert(addComponents!short(context, secondRun, shorts[]), "transactional batch succeeds");
	assert(getComponent!short(context, secondRun + 2) == 3, "transactional batch value visible before rollback");
	ecrs.context.transaction.rollbackTransaction(context);
	foreach (i; 0 .. 3)
		assert(!hasComponent!short(context, cast(EntityId)(secondRun + i)), "rollback removed all batch components");
}
