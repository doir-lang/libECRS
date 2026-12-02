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


version(unittest) {
	private struct Tracked {
		int value;
		__gshared int finalized;
		void finalize() @nogc nothrow {
			if (value != 0) ++finalized;
			value = 0;
		}
	}

	// Every kind of change a transaction journals; false at the first refused one.
	private bool transactionScript(ref ecrs.context.store.Context context, ecrs.registry.EntityId kept, ecrs.registry.EntityId doomed) @trusted {
		static import ecrs.relation;
		alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);
		ecrs.registry.EntityId fresh = ecrs.context.store.addEntity(context);
		if (fresh == ecrs.registry.invalidEntity || ecrs.context.store.addComponent!Tracked(context, fresh) is null) return false;
		ecrs.context.store.getForWriting!Tracked(context, fresh).value = 7;
		Many list;
		if (!fp.dynarray.pushBack(list.related, fresh)) return false;
		if (!ecrs.context.store.setComponent!Many(context, kept, list)) return false;
		if (!ecrs.context.store.setComponent!int(context, kept, 11) || !ecrs.context.store.setComponent!int(context, kept, 12)) return false;
		if (!ecrs.context.store.removeComponent!Tracked(context, kept) || ecrs.context.store.addComponent!Tracked(context, kept) is null) return false;
		ecrs.context.store.getForWriting!Tracked(context, kept).value = 9;
		if (!ecrs.context.store.removeEntity(context, doomed)) return false;
		ecrs.registry.EntityId brief = ecrs.context.store.addEntity(context);
		if (brief == ecrs.registry.invalidEntity || !ecrs.context.store.setComponent!int(context, brief, 3) || !ecrs.context.store.removeEntity(context, brief)) return false;
		// A component cleared in a transaction is journaled owner by owner, so a rollback brings each back.
		if (!ecrs.context.store.setComponent!short(context, kept, 6)) return false;
		return ecrs.context.store.clearComponent(context, ecrs.registry.componentId!short());
	}

	private fp.dynarray.DynamicArray!ubyte snapshot(ref ecrs.context.store.Context context) {
		static import ecrs.serialization;
		auto bytes = ecrs.serialization.serialize(context);
		assert(!bytes.isNull, "snapshot serialized the store");
		return bytes.get;
	}
}

@system unittest {
	// Transactions: a rollback restores the store exactly, even after any refused allocation, and allocates nothing itself; a commit keeps the changes.
	static import ecrs.relation;
	static import fp.testing;
	alias Many = ecrs.relation.Relation!(ecrs.relation.dynamicArity);

	size_t refusals = 0;
	foreach (commit; [false, true])
		for (size_t budget = 0;; ++budget) {
			Tracked.finalized = 0;
			auto context = ecrs.context.store.create();
			scope(exit) ecrs.context.store.free(context);
			ecrs.registry.EntityId kept = ecrs.context.store.addEntity(context), doomed = ecrs.context.store.addEntity(context), freed = ecrs.context.store.addEntity(context);
			// `freed`'s components leave holes, which the transaction's additions reuse and a rollback must give back in order.
			ecrs.context.store.addComponent!Tracked(context, freed).value = 3;
			assert(ecrs.context.store.setComponent!int(context, freed, 5), "component value was set");
			assert(ecrs.context.store.setComponent!int(context, kept, 10), "kept's int set");
			assert(ecrs.context.store.setComponent!short(context, doomed, 4), "doomed's short set");
			Many list;
			assert(fp.dynarray.pushBack(list.related, doomed), "doomed appended to the relation");
			assert(ecrs.context.store.setComponent!Many(context, kept, list), "component value was set");
			ecrs.context.store.addComponent!Tracked(context, kept).value = 1;
			ecrs.context.store.addComponent!Tracked(context, doomed).value = 2;
			assert(ecrs.context.store.removeEntity(context, freed), "entity was removed");
			Tracked.finalized = 0;
			int* held = &ecrs.context.store.getForWriting!int(context, kept);
			auto before = snapshot(context);
			scope(exit) fp.dynarray.free(before);

			assert(!inTransaction(context), "no transaction is open");
			beginTransaction(context);
			assert(inTransaction(context), "transaction is open");
			auto previous = fp.testing.limitAllocations(budget);
			immutable done = transactionScript(context, kept, doomed);
			if (!done) ++refusals;
			if (!done || !commit) {
				// Nothing is left to allocate with: the rollback must manage without.
				fp.testing.restoreAllocator(previous);
				previous = fp.testing.limitAllocations(0);
				rollbackTransaction(context);
				fp.testing.restoreAllocator(previous);
				auto after = snapshot(context);
				scope(exit) fp.dynarray.free(after);
				assert(after.slice == before.slice, "rollback restored serialized store state identically");
				if (done) assert(Tracked.finalized == 2, "rollback ended the two Tracked the script added"); // fresh's and kept's new Tracked, once each
				assert(ecrs.context.store.getComponent!Tracked(context, kept).value == 1, "rollback restored kept's Tracked");
				assert(ecrs.context.store.getComponent!Tracked(context, doomed).value == 2, "rollback restored doomed's Tracked");
				assert(&ecrs.context.store.getComponent!int(context, kept) is held, "rollback kept kept's int in place");
				assert(*held == 10, "rollback restored kept's int");
				assert(ecrs.context.store.addEntity(context) == freed, "rollback restored the freelist"); // the freelist is back too
				if (done) break;
				continue;
			}
			fp.testing.restoreAllocator(previous);
			assert(Tracked.finalized == 0, "no lifetime ended before the commit");
			commitTransaction(context);
			assert(!inTransaction(context), "commit closed the transaction");
			assert(!ecrs.context.store.hasComponent!short(context, kept), "the committed removal of kept's short stays");
			assert(Tracked.finalized == 2, "commit ended kept's old Tracked and doomed's"); // kept's old Tracked and doomed's
			assert(&ecrs.context.store.getComponent!int(context, kept) is held, "commit kept kept's int in place");
			assert(*held == 12, "commit kept the new int value");
			assert(ecrs.context.store.getComponent!Tracked(context, kept).value == 9, "commit kept kept's new Tracked");
			assert(ecrs.context.store.getComponent!Many(context, kept).related[0] == 4, "commit kept the relabelled relation");
			assert(!ecrs.context.store.hasComponent!short(context, doomed), "the committed removal of doomed's short stays");
			assert(context.indexTable[doomed].isNull, "the removed entity's index list was released");
			assert(ecrs.context.store.entityCount(context) == 3, "commit kept the live entity count");
			assert(context.indexTable.size == 6, "commit kept the added entities' slots");
			break;
		}
	assert(refusals >= 20, "every allocation in the script was refused in turn, once per mode");

	// Freeing a context with a transaction open keeps its changes and ends every lifetime once.
	Tracked.finalized = 0;
	{
		auto context = ecrs.context.store.create();
		scope(exit) ecrs.context.store.free(context);
		ecrs.registry.EntityId entity = ecrs.context.store.addEntity(context);
		ecrs.context.store.addComponent!Tracked(context, entity).value = 1;
		beginTransaction(context);
		assert(ecrs.context.store.setComponent!Tracked(context, entity, Tracked(2)), "component value was set");
		assert(ecrs.context.store.removeComponent!Tracked(context, entity), "component was removed");
		assert(Tracked.finalized == 0, "no lifetime ends before the context is freed");
	}
	assert(Tracked.finalized == 2, "freeing the context ended each lifetime once");
}

@system unittest {
	// Concurrent writes: threads change components of their own entities inside a transaction, which a rollback undoes exactly and a commit keeps.
	static import bc.threadpool;
	static struct Job { ecrs.context.store.Context* context; ecrs.registry.EntityId first; size_t count; bool ok; }
	static void write(void* argument) @nogc nothrow {
		auto job = cast(Job*) argument;
		job.ok = true;
		foreach (i; 0 .. job.count) {
			immutable entity = cast(ecrs.registry.EntityId) (job.first + i);
			job.ok &= ecrs.context.store.setComponent!int(*job.context, entity, cast(int) entity)
				&& ecrs.context.store.setComponent!short(*job.context, entity, 7)
				&& ecrs.context.store.setComponent!int(*job.context, entity, cast(int) entity * 2);
			if (entity % 3 == 0) job.ok &= ecrs.context.store.removeComponent!short(*job.context, entity);
		}
	}
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "thread pool created");
	scope(exit) bc.threadpool.free(pool);
	foreach (commit; [false, true]) {
		auto context = ecrs.context.store.create();
		scope(exit) ecrs.context.store.free(context);
		ecrs.registry.EntityId kept = ecrs.context.store.addEntity(context);
		assert(ecrs.context.store.setComponent!int(context, kept, 1), "component value was set");
		auto before = snapshot(context);
		scope(exit) fp.dynarray.free(before);
		beginTransaction(context);
		immutable first = ecrs.context.store.addEntities(context, 400);
		assert(first != ecrs.registry.invalidEntity, "addEntities reserved a block of ids");
		Job[8] jobs;
		bc.threadpool.Job[8] work;
		foreach (i, ref job; jobs) {
			job = Job(&context, cast(ecrs.registry.EntityId) (first + i * 50), 50);
			work[i] = bc.threadpool.Job(&write, &job);
		}
		// A reservation given back, as a step failing before the phase opens would, leaves the storages as they were.
		immutable slots = ecrs.storage.slotCount(*context.getStorage!int());
		assert(reserveConcurrentAdds!int(context, 400), "reserved slots for concurrent additions");
		cancelConcurrentAdds(context);
		assert(ecrs.storage.slotCount(*context.getStorage!int()) == slots, "a cancelled reservation leaves the slot count");
		assert(!context.getStorage!int().claimLimit, "a cancelled reservation leaves no claim limit");
		assert(reserveConcurrentAdds!int(context, 400), "reserved int slots for concurrent additions");
		assert(reserveConcurrentAdds!short(context, 400), "reserved short slots for concurrent additions");
		beginConcurrentWrites(context);
		assert(bc.threadpool.run(pool, work[]), "thread pool executed batch");
		endConcurrentWrites(context);
		foreach (ref job; jobs) assert(job.ok, "every job added its components");
		if (!commit) {
			rollbackTransaction(context);
			auto after = snapshot(context);
			scope(exit) fp.dynarray.free(after);
			assert(after.slice == before.slice, "rollback restored serialized store state identically");
			continue;
		}
		commitTransaction(context);
		foreach (i; 0 .. 400) {
			immutable entity = cast(ecrs.registry.EntityId) (first + i);
			assert(ecrs.context.store.getComponent!int(context, entity) == entity * 2, "each committed int holds its job's value");
			assert(ecrs.context.store.hasComponent!short(context, entity) == (entity % 3 != 0), "each committed short is present unless its job removed it");
		}

		// A storage only written in place, never prepared, still counts the phase as a change; one only read does not.
		immutable written = ecrs.context.store.generation(context, ecrs.registry.componentId!int());
		immutable read = ecrs.context.store.generation(context, ecrs.registry.componentId!short());
		beginConcurrentWrites(context);
		ecrs.context.store.getForWriting!int(context, first) = 9;
		cast(void) ecrs.context.store.getComponent!short(cast(const) context, first % 3 ? first : cast(ecrs.registry.EntityId) (first + 1));
		endConcurrentWrites(context);
		assert(ecrs.context.store.generation(context, ecrs.registry.componentId!int()) > written, "storage generation advanced after mutation");
		assert(ecrs.context.store.generation(context, ecrs.registry.componentId!short()) == read, "storage generation stayed unchanged");

		// Slots prepared and never claimed are given back when the phase ends.
		assert(reserveConcurrentAdds!long(context, 5), "reserved slots for concurrent additions");
		beginConcurrentWrites(context);
		endConcurrentWrites(context);
		assert(ecrs.storage.slotCount(context.storages[ecrs.registry.componentId!long()]) == 0, "slots prepared and never claimed are given back");
	}
}
