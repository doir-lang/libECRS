/// Transactions and concurrent write phases on a `Context`.
module ecrs.context.transaction;

static import bc.monitor;
static import ecrs.context.store;
import ecrs.context.store : existingStorage, getStorage, hasComponent, journalStorage, structureFree, validateHeader, validateInvariants;
static import ecrs.registry;
static import ecrs.storage;
import ecrs.storage : beginQuiet, detach, endClaims, endQuiet, finalizeBytes, getForWriting, prepareClaims, reattach, release, restore;
static import fp.dynarray;
import fp.dynarray : back, clear, removeLast, size, slice;
static import fp.lifecycle;
static import fp.pointer;

@nogc nothrow:


// --- transactions ------------------------------------------------------------

// wrapper: reads the transaction flag
/// Whether a transaction is open on `self`.
///
/// Params:
///   self = Context to query.
///
/// Returns: True if a transaction is currently open on `self`.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(!inTransaction(context));
/// beginTransaction(context);
/// assert(inTransaction(context));
/// commitTransaction(context);
/// ---
bool inTransaction(const ref ecrs.context.store.Context self) { return self.transaction; }

/// Starts a rollbackable transaction on `self` (transactions do not nest).
/// All subsequent changes made through `ecrs.context` are recorded in a journal until you call `commitTransaction` to keep them or `rollbackTransaction` to undo them.
///
/// While a transaction is open, `addEntity` never reuses freed ids, removed entities and components keep their slots until commit, and in-place value edits must go through `setComponent` (direct writes via `getComponent` pointers are not journaled).
/// Entity renumbering, compaction, and storage sorting are disallowed during a transaction.
///
/// Params:
///   self = Context on which to open a transaction.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// beginTransaction(context);
/// ecrs.context.EntityId entity = ecrs.context.addEntity(context);
/// rollbackTransaction(context);
/// assert(ecrs.context.entityCount(context) == 1);
/// assert(entity == 1);
/// ---
void beginTransaction(ref ecrs.context.store.Context self) {
	assert(!self.transaction, "transactions do not nest");
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(self.validateInvariants, "context violates invariants before transaction");

	self.transaction = true;
	self.firstNew = self.indexTable.size;

	assert(bc.monitor.read(self.journal).value.entries.size == 0, "transaction began over non-empty journal");
}

/// Commits the open transaction on `self`, keeping all changes made since `beginTransaction`.
/// Finalizes and frees any deferred entity/component removals and old values replaced by `setComponent`.
///
/// Params:
///   self = Context whose open transaction is committed.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId entity = ecrs.context.addEntity(context);
/// *ecrs.context.addComponent!int(context, entity) = 1;
/// beginTransaction(context);
/// assert(ecrs.context.setComponent!int(context, entity, 2));
/// commitTransaction(context);
/// assert(ecrs.context.getComponent!int(context, entity) == 2);
/// assert(!inTransaction(context));
/// ---
void commitTransaction(ref ecrs.context.store.Context self) @trusted {
	assert(self.transaction, "committing outside transaction");
	assert(!self.concurrent, "committing during concurrent writes");

	{
		auto journal = bc.monitor.write(self.journal);
		assert(validateTransaction(self, journal.value), "transaction journal violates invariants before commit");
		foreach (entry; journal.value.entries.slice) final switch (entry.kind) {
			case ecrs.context.store.JournalKind.touchedStorage:
				break;
			case ecrs.context.store.JournalKind.removedEntity:
				fp.dynarray.free(self.indexTable[entry.entity]);
				break;
			case ecrs.context.store.JournalKind.removedComponent:
				self.existingStorage(entry.componentId).release(entry.slot);
				break;
			case ecrs.context.store.JournalKind.replacedComponent:
				self.existingStorage(entry.componentId).finalizeBytes(journal.value.saved.ptr + entry.saved);
				break;
		}
		endTransaction(self, journal.value);
	}

	assert(self.validateInvariants, "transaction commit broke store invariants");
}

/// Cancels the open transaction on `self` and undoes all journaled changes in reverse order, restoring every entity and component to its state before `beginTransaction`.
/// Storage generations remain incremented and any grown buffer capacity stays allocated.
///
/// Params:
///   self = Context whose open transaction is rolled back.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId entity = ecrs.context.addEntity(context);
/// *ecrs.context.addComponent!int(context, entity) = 1;
/// beginTransaction(context);
/// assert(ecrs.context.setComponent!int(context, entity, 2));
/// assert(ecrs.context.removeComponent!int(context, entity));
/// assert(ecrs.context.addComponent!short(context, entity) !is null);
/// rollbackTransaction(context);
/// assert(ecrs.context.getComponent!int(context, entity) == 1);
/// assert(!ecrs.context.hasComponent!short(context, entity));
/// ---
void rollbackTransaction(ref ecrs.context.store.Context self) @trusted {
	assert(self.transaction, "rolling back outside transaction");
	assert(!self.concurrent, "rolling back during concurrent writes");

	{
		auto journal = bc.monitor.write(self.journal);
		assert(validateTransaction(self, journal.value), "transaction journal violates invariants before rollback");
		foreach_reverse (entry; journal.value.entries.slice) final switch (entry.kind) {
			case ecrs.context.store.JournalKind.touchedStorage:
				self.existingStorage(entry.componentId).restore(entry.componentId, self.indexTable, entry.slot, entry.saved);
				break;
			case ecrs.context.store.JournalKind.removedEntity:
				assert(self.freelist.size > 0, "freelist empty on removedEntity rollback");
				assert(*self.freelist.back == entry.entity, "removed entity missing from end of freelist");
				cast(void) self.freelist.removeLast();
				break;
			case ecrs.context.store.JournalKind.removedComponent:
				// An addition after the removal gave `entity` a new slot, which its storage's `touchedStorage` reclaims further on.
				if (self.hasComponent(entry.entity, entry.componentId)) cast(void) self.existingStorage(entry.componentId).detach(entry.componentId, self.indexTable, entry.entity);
				self.existingStorage(entry.componentId).reattach(entry.componentId, self.indexTable, entry.entity, entry.slot);
				break;
			case ecrs.context.store.JournalKind.replacedComponent:
				auto storage = &self.existingStorage(entry.componentId);
				void* component = (*storage).getForWriting(entry.slot);
				(*storage).finalizeBytes(component);
				fp.lifecycle.copy((cast(ubyte*) component)[0 .. storage.elementSize], journal.value.saved[entry.saved .. entry.saved + storage.elementSize]);
				break;
		}
		// The entities it added are the tail of the table; restoring their storages has taken every component off them.
		cast(void) self.indexTable.removeLast(self.indexTable.size - self.firstNew);
		endTransaction(self, journal.value);
	}

	assert(self.validateInvariants, "transaction rollback broke store invariants");
}


// --- concurrent writes -------------------------------------------------------

/// Pre-allocates `count` component slots for `componentId` so worker threads can add components lock-free during a concurrent-writes phase without reallocating storage.
/// Call this before `beginConcurrentWrites` for every component type that parallel workers will add (`count` is the total number of additions across all workers).
///
/// Returns `false` if allocation fails, leaving the storage unchanged.
///
/// Params:
///   self = Context owning the storage.
///   componentId = Registered component type identifier.
///   count = Maximum number of concurrent additions to pre-allocate slots for.
///   elementSize = Byte size per element, or `Storage.unknownSize` to use the registered size.
///
/// Returns: True if `count` slots were reserved, or false if allocation failed.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(reserveConcurrentAdds(context, ecrs.registry.componentId!int(), 8, int.sizeof));
/// beginConcurrentWrites(context);
/// endConcurrentWrites(context);
/// ---
bool reserveConcurrentAdds(ref ecrs.context.store.Context self, ecrs.registry.ComponentId componentId, size_t count, size_t elementSize = ecrs.storage.Storage.unknownSize) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(!self.concurrent, ecrs.context.store.concurrentStructure);

	immutable elementBytes = elementSize == ecrs.storage.Storage.unknownSize ? ecrs.registry.elementSizeOf(componentId) : elementSize;
	assert(elementBytes != ecrs.storage.Storage.unknownSize, "reserving additions of component of unknown size");
	auto storage = self.getStorage(componentId, elementBytes);
	immutable reserved = storage !is null && (!self.transaction || self.journalStorage(*storage, componentId)) && (*storage).prepareClaims(count);

	assert(!reserved || count == 0 || storage.claimLimit >= count, "reserved fewer additions than asked for");
	return reserved;
}

/// Ditto, for component `(T, unique)`.
/// Returns false also if `T` cannot be registered.
///
/// Params:
///   T = Component type to reserve concurrent additions for.
///   unique = Optional uniqueness discriminator.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(reserveConcurrentAdds!int(context, 8));
/// beginConcurrentWrites(context);
/// endConcurrentWrites(context);
/// ---
template reserveConcurrentAdds(T, size_t unique = 0) {
	bool reserveConcurrentAdds(ref ecrs.context.store.Context self, size_t count) {
		immutable id = ecrs.registry.componentId!(T, unique)();
		return id != fp.pointer.notFound && .reserveConcurrentAdds(self, id, count, T.sizeof);
	}
}

/// Releases any slots pre-allocated by `reserveConcurrentAdds` if you abort before calling `beginConcurrentWrites`.
/// Storages without an active reservation are left untouched.
///
/// Params:
///   self = Context whose unused concurrent reservations are released.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(reserveConcurrentAdds!int(context, 8));
/// cancelConcurrentAdds(context);
/// ecrs.context.EntityId entity = ecrs.context.addEntity(context);
/// assert(ecrs.context.addComponent!int(context, entity) !is null);
/// assert(ecrs.storage.liveCount(*ecrs.context.getStorage!int(context)) == 1);
/// ---
void cancelConcurrentAdds(ref ecrs.context.store.Context self) @trusted {
	assert(!self.concurrent, "cancelling reservations during concurrent writes");

	foreach (i; 0 .. self.storages.size)
		if (self.storages[i].elementSize != ecrs.storage.Storage.unknownSize) self.storages[i].endClaims();

	foreach (i; 0 .. self.storages.size) assert(!self.storages[i].claimLimit, "storage still reserved after cancelling");
}

/// Opens a concurrent-writes phase (ended by `endConcurrentWrites`) during which multiple threads may add, set, and remove components on distinct existing entities in parallel.
/// Before entering, call `reserveConcurrentAdds` for every component type that workers will add; removals during concurrent writes are only permitted inside an open transaction.
/// Creating or deleting entities, creating new storages, renumbering, and sorting are disallowed until `endConcurrentWrites`.
///
/// Params:
///   self = Context entering a concurrent-writes phase.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.context.EntityId entity = ecrs.context.addEntity(context);
/// assert(reserveConcurrentAdds!int(context, 1));
/// assert(reserveConcurrentAdds!short(context, 1));
/// beginConcurrentWrites(context);
/// // Any thread may write here, each to its own entities.
/// assert(ecrs.context.setComponent!int(context, entity, 3));
/// assert(ecrs.context.setComponent!short(context, entity, 4));
/// endConcurrentWrites(context);
/// assert(ecrs.context.getComponent!int(context, entity) == 3);
/// ---
void beginConcurrentWrites(ref ecrs.context.store.Context self) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(!self.concurrent, "concurrent writes do not nest");
	assert(self.transaction || self.validateInvariants, "context violates invariants before concurrent writes");

	self.concurrent = true;
	foreach (i; 0 .. self.storages.size) self.storages[i].beginQuiet();
}

/// Ends the concurrent-writes phase once all writer threads have finished, releasing any unused pre-allocated slots.
///
/// Params:
///   self = Context leaving the concurrent-writes phase.
///
/// Examples:
/// ---
/// ecrs.context.Context context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// beginConcurrentWrites(context);
/// endConcurrentWrites(context);
/// ---
void endConcurrentWrites(ref ecrs.context.store.Context self) @trusted {
	assert(self.structureFree, ecrs.context.store.structuralChange);
	assert(self.concurrent, "ending concurrent writes that did not begin");

	self.concurrent = false;
	foreach (i; 0 .. self.storages.size) {
		self.storages[i].endQuiet();
		self.storages[i].endClaims();
	}

	assert(self.transaction || self.validateInvariants, "concurrent writes broke store invariants");
	foreach (i; 0 .. self.storages.size) {
		assert(!self.storages[i].quiet, "storage left quiet after concurrent writes");
		assert(!self.storages[i].claimLimit, "storage left claiming after concurrent writes");
	}
}


// --- helpers -----------------------------------------------------------------

private bool validateTransaction(const ref ecrs.context.store.Context self, const ref ecrs.context.store.Journal journal) @trusted {
	bool ok = self.validateHeader
		&& fp.dynarray.validateInvariants(journal.entries)
		&& fp.dynarray.validateInvariants(journal.saved);
	foreach (entry; journal.entries.slice) final switch (entry.kind) {
		case ecrs.context.store.JournalKind.touchedStorage:
			ok = ok && entry.componentId < self.storages.size && self.storages[entry.componentId].journaled;
			break;
		case ecrs.context.store.JournalKind.removedEntity:
			ok = ok && entry.entity != ecrs.registry.invalidEntity && entry.entity < self.indexTable.size;
			break;
		case ecrs.context.store.JournalKind.removedComponent:
			ok = ok && entry.componentId < self.storages.size && entry.slot < ecrs.storage.slotCount(self.storages[entry.componentId]);
			break;
		case ecrs.context.store.JournalKind.replacedComponent:
			ok = ok && entry.componentId < self.storages.size && entry.saved + self.storages[entry.componentId].elementSize <= journal.saved.size;
			break;
	}
	return ok;
}

// Empties `journal`, which the caller holds as `self`'s.
private void endTransaction(ref ecrs.context.store.Context self, ref ecrs.context.store.Journal journal) @trusted {
	foreach (entry; journal.entries.slice)
		if (entry.kind == ecrs.context.store.JournalKind.touchedStorage) self.existingStorage(entry.componentId).journaled = false;
	journal.entries.clear();
	journal.saved.clear();
	self.transaction = false;

	foreach (i; 0 .. self.storages.size) assert(!self.storages[i].journaled, "storage still journaled after transaction");
}
