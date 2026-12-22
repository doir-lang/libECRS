/// Query execution, memoization, validation, early cutoff, cycle handling, eviction, reverse-edge building, and parallel `demandEach` for `ecrs.query`.
module ecrs.query.execution;

static import bc.monitor;
static import bc.platform;
static import bc.spinlock;
static import bc.spinlock.striped;
static import bc.thread;
static import bc.threadpool;
static import core.atomic;
static import ecrs.context;
static import ecrs.query.components;
import ecrs.query.runtime : abandon, fail, frameOf, hasOwnReports, markReadersStale, packVerification, read, runsNoQuery, verifiedRevision, waitForRunner;
import ecrs.query.types : attached, baseEngine, beginExclusive, ByQueryKey, deferringReports, endExclusive, EngineErrorKind, FallbackSlot, Frame, freeFallback, freeFallbacks, hostEngine, isQuery, isQueryEngine, joinDemand, keysEqual, leaveDemand, local, notRunning, QueryEngine, QueryTable, safepoint, sharing, TableEntry, TableState, tryRunAlone, valuesEqual;
static import ecrs.registry;
static import ecrs.schedules;
static import ecrs.storage;
static import fp.algorithms;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;
static import fp.string.numbers;
static import std.algorithm.sorting;


@nogc nothrow:


// --- reverse dependency edge building ----------------------------------------

/// Rebuilds every reverse dependency edge (`ReadBy`) from each query's `Reads` list and clears `engine.edgesMissing` so subsequent edits push staleness only to affected queries.
/// Shares work across `engine.workers` when the edge count exceeds `parallelEdges`; must be called while no thread is demanding.
/// Returns false on allocation refusal, leaving `engine.edgesMissing` set.
///
/// Params:
///   engine = Target query engine.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// engine.edgesMissing = true;
/// assert(buildDependents(engine));
/// assert(!engine.edgesMissing);
/// ---
bool buildDependents(ref QueryEngine engine) @trusted {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "cannot call buildDependents while queries run");
	auto store = engine.store;
	auto existing = ecrs.context.getStorage(*store, ecrs.registry.componentId!(ecrs.query.components.ReadBy)(), ecrs.query.components.ReadBy.sizeof);
	if (existing is null) return false;
	foreach (entity; ecrs.storage.slotOwnersOf(*existing))
		if (entity != ecrs.registry.invalidEntity)
			fp.dynarray.clear(ecrs.context.getForWriting!(ecrs.query.components.ReadBy)(*store, entity).related);

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) queries;
	fp.dynarray.DynamicArray!(const(ecrs.registry.EntityId)[]) reads;
	fp.dynarray.DynamicArray!BuildShare shares;
	scope(exit) {
		fp.dynarray.free(queries);
		fp.dynarray.free(reads);
		fp.dynarray.free(shares);
	}
	auto readStorage = ecrs.context.getStorage(*store, ecrs.registry.componentId!(ecrs.query.components.Reads)(), ecrs.query.components.Reads.sizeof);
	if (readStorage is null) return false;
	size_t total = 0;
	size_t bound = 0;
	foreach (queryEntity; ecrs.storage.slotOwnersOf(*readStorage)) {
		if (queryEntity == ecrs.registry.invalidEntity) continue;
		auto slice = fp.dynarray.slice(ecrs.context.getComponent!(ecrs.query.components.Reads)(*store, queryEntity).related);
		if (!fp.dynarray.pushBack(queries, queryEntity) || !fp.dynarray.pushBack(reads, slice)) return false;
		total += slice.length;
		foreach (dependency; slice)
			if (dependency >= bound) bound = dependency + 1;
	}
	return runBuildShares(engine, fp.dynarray.slice(queries), fp.dynarray.slice(reads), shares, total, bound);
}


// --- lookup, running queries, and reading sessions ---------------------------

/// Returns the query entity of `Q` at `key`, or `ecrs.registry.invalidEntity` if `Q` has never been demanded at `key`.
/// Falls back to linear scan when a stale post-renumbering table cannot be rehashed.
///
/// Params:
///   Q = Query type.
///   engine = Target query engine.
///   key = Lookup key.
///
/// Returns: Query entity id, or `ecrs.registry.invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// struct Unseen {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(find!Unseen(engine, 1) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId find(Q)(ref QueryEngine engine, const Q.Key key) @trusted {
	auto table = ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store);
	if (table is null) return ecrs.registry.invalidEntity;
	{
		auto guard = bc.monitor.read(table.state);
		if (!guard.value.stale) return lookup!Q(guard.value, key);
	}
	auto guard = bc.monitor.write(table.state);
	cast(void) rehashIfStale!Q(guard.value);
	immutable queryEntity = lookup!Q(guard.value, key);
	assert(queryEntity == ecrs.registry.invalidEntity || ecrs.context.hasComponent!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity), "query table entry points to matching QueryKey");
	return queryEntity;
}

/// Returns whether `queryEntity` is currently running on the calling thread's stack.
///
/// Params:
///   engine = Target query engine.
///   queryEntity = Candidate query entity.
///
/// Returns: True when `queryEntity` is active on this thread's stack.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// ecrs.query.types.QueryEngine engine;
/// assert(!running(engine, 1));
/// ---
bool running(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	return frameOf(engine, queryEntity) != notRunning;
}

/// Marks the active stack frames from running `queryEntity` upward as cyclic and invokes `reportHooks.recordEngineError` with `EngineErrorKind.runningEffect`.
/// Returns false on allocation refusal (calling `fail`) or when a worker abandons a cycle for serial replay.
///
/// Params:
///   engine = Active query engine.
///   queryEntity = Running query entity whose effect was depended upon.
///
/// Returns: True on success, false on refusal or worker abandonment.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// struct SelfEffect {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.QueryEngine engine, int key) @nogc nothrow {
/// 		assert(reportRunning(engine, ecrs.query.currentQuery(engine)));
/// 		return key;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// assert(*query!SelfEffect(engine, 0) == 0);
/// ---
bool reportRunning(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	immutable headFrame = frameOf(engine, queryEntity);
	assert(headFrame != notRunning, "reportRunning requires a query active on this thread");
	assert(headFrame < fp.dynarray.size(local.stack), "headFrame is within active stack");
	if (deferringReports) {
		abandon(engine);
		return false;
	}
	foreach (ref frame; local.stack[headFrame .. fp.dynarray.size(local.stack)]) frame.cycle = true;
	return reportChain(engine, EngineErrorKind.runningEffect, headFrame);
}

/// Demands the memoized value of query `Q` at `key`, computing on first demand or re-validating against `engine.revision`.
/// Records the dependency in the calling query (if any), handles cycles (`cycleFallback` or `EngineErrorKind.cycle`), enforces `depthLimit`, and supports concurrent multi-threaded demands.
/// Returns null on cycle without fallback, depth-limit exceeded, or allocation refusal (`engine.refused`).
///
/// Params:
///   Q = Query type conforming to `isQuery!(Q, E)`.
///   E = `QueryEngine` or offset-0 host wrapper type.
///   engine = Target engine.
///   key = Query key.
///
/// Returns: Pointer to memoized `Q.Value` (or cycle fallback slot), or null on failure.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// struct Loop {
/// 	alias Key = int;
/// 	alias Value = bool;
/// 	static bool compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow {
/// 		return query!Loop(engine, key) is null;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(*query!Loop(engine, 1));
/// ---
const(Q.Value)* query(Q, E)(ref E engine, Q.Key key) if (isQueryEngine!E && isQuery!(Q, E)) {
	auto base = &baseEngine(engine);
	assert(base.store !is null, "cannot demand on an engine with no store");
	if (!runsNoQuery(*base)) {
		safepoint(*base);
		return demand!(Q, E)(*base, key);
	}
	immutable reading = sharing(*base);
	for (;;) {
		if (reading) safepoint(*base);
		else beginReading(*base);
		local.abandoned = false;
		auto value = demand!(Q, E)(*base, key);
		immutable abandoned = local.abandoned;
		if (!reading) endReading(*base);
		assert(reading == sharing(*base), "demand preserved thread gate sharing state");
		if (!abandoned || deferringReports) return value;
		bc.thread.yield();
	}
}

/// Brings `queryEntity` up to date via its type-erased `Hooks.bringUpToDate`, entering a reading session if called outside an active demand.
///
/// Params:
///   engine = Target query engine.
///   queryEntity = Query entity to refresh.
///
/// Returns: True when `queryEntity` is verified current, false on cycle/depth/refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// struct Pass {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(*query!Pass(engine, 5) == 5);
/// assert(refreshQuery(engine, find!Pass(engine, 5)));
/// ---
bool refreshQuery(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	immutable needsReading = runsNoQuery(engine) && !sharing(engine);
	if (needsReading) beginReading(engine);
	immutable ok = ecrs.context.getComponent!(ecrs.query.components.Hooks)(*engine.store, queryEntity).bringUpToDate(engine, queryEntity);
	if (needsReading) endReading(engine);
	return ok;
}

/// Enters `engine`'s shared reading section outside any query so the calling thread can safely inspect the store while other threads demand.
///
/// Params:
///   engine = Target query engine.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// beginReading(engine);
/// assert(!ecrs.context.hasComponent!int(store, entity));
/// endReading(engine);
/// ---
void beginReading(ref QueryEngine engine) {
	assert(runsNoQuery(engine), "cannot call beginReading inside an active query");
	assert(!sharing(engine), "cannot nest beginReading while already sharing");
	for (;;) {
		revalidateIfAlone(engine);
		joinDemand(engine);
		if (!core.atomic.atomicLoad(bc.platform.asShared(engine.demandsBlocked))) {
			assert(sharing(engine), "thread shares engine gate after beginReading");
			return;
		}
		leaveDemand(engine);
		while (core.atomic.atomicLoad(bc.platform.asShared(engine.demandsBlocked))) bc.thread.yield();
	}
}

/// Leaves `engine`'s shared reading section paired with `beginReading`.
///
/// Params:
///   engine = Target query engine.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// beginReading(engine);
/// endReading(engine);
/// ---
void endReading(ref QueryEngine engine) {
	assert(sharing(engine), "endReading requires matching beginReading");
	assert(runsNoQuery(engine), "cannot call endReading while a query runs");
	leaveDemand(engine);
	assert(!sharing(engine), "thread no longer shares gate after endReading");
}

/// Brings stale queries that have downstream readers up to date (propagating changes and invoking `onStale` hooks) so unreached queries can be reused in O(1).
/// Returns false if settling failed, setting `engine.edgesMissing`.
///
/// Params:
///   engine = Target query engine.
///
/// Returns: True when all queued stale queries settled cleanly.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(revalidateStale(engine));
/// ---
bool revalidateStale(ref QueryEngine engine) {
	assert(runsNoQuery(engine), "cannot settle stale queries inside a running query");
	if (!attached(engine) || !local.holding) {
		revalidateIfAlone(engine);
		return !core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing));
	}
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandsBlocked)), "settling requires demands to be blocked");
	if (fp.dynarray.size(bc.monitor.read(engine.staleQueue).value) == 0) return true;
	engine.settling = true;
	scope(exit) engine.settling = false;
	for (;;) {
		ecrs.registry.EntityId queryEntity;
		{
			auto pending = bc.monitor.write(engine.staleQueue);
			if (fp.dynarray.size(pending.value) == 0) break;
			queryEntity = *fp.dynarray.back(pending.value);
			cast(void) fp.dynarray.removeLast(pending.value);
		}
		assert(core.atomic.atomicLoad(bc.platform.asShared(engine.staleQueued)) > 0, "staleQueued count stays positive while popping");
		core.atomic.atomicOp!"-="(bc.platform.asShared(engine.staleQueued), 1);
		const verified = ecrs.context.findComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity);
		auto info = ecrs.context.findComponent!(ecrs.query.components.Hooks)(*engine.store, queryEntity);
		if (info !is null && info.stale !is null) info.stale(engine, queryEntity);
		auto readers = ecrs.context.findComponent!(ecrs.query.components.ReadBy)(*engine.store, queryEntity);
		if (verified is null || info is null || verified.revision == 0 || !verified.stale || readers is null || fp.dynarray.size(readers.related) == 0)
			continue;
		if (!info.bringUpToDate(engine, queryEntity)) {
			engine.edgesMissing = true;
			fp.dynarray.clear(bc.monitor.write(engine.staleQueue).value);
			core.atomic.atomicStore(bc.platform.asShared(engine.staleQueued), size_t(0));
			return false;
		}
	}
	return true;
}

/// Evicts the memoized value, produced outputs, created entities, and reports of `Q` at `key` so its next demand recomputes it.
/// Must be called while no thread is demanding.
///
/// Params:
///   Q = Query type.
///   E = `QueryEngine` or offset-0 host wrapper type.
///   engine = Target engine.
///   key = Query key to evict.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// struct Halve {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key / 2; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(*query!Halve(engine, 2) == 1);
/// evict!Halve(engine, 2);
/// assert(*query!Halve(engine, 2) == 1);
/// ---
void evict(Q, E)(ref E engine, Q.Key key) if (isQueryEngine!E && isQuery!(Q, E)) {
	auto base = &baseEngine(engine);
	assert(core.atomic.atomicLoad(bc.platform.asShared(base.demandingThreads)) == 0, "cannot evict while threads demand");
	immutable queryEntity = find!Q(*base, key);
	if (queryEntity == ecrs.registry.invalidEntity) return;
	reset!Q(*base, queryEntity);
	assert(!reusableUnchecked(*base, queryEntity), "evicted query is no longer reusable");
}

/// Returns whether `Q` at `key` is already verified and untouched by any change since its last verification.
///
/// Params:
///   Q = Query type.
///   E = `QueryEngine` or offset-0 host wrapper type.
///   engine = Target engine.
///   key = Query key to inspect.
///
/// Returns: True when `Q(key)` can be reused without checking dependencies.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// struct Third {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key / 3; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(!upToDate!Third(engine, 3));
/// assert(*query!Third(engine, 3) == 1);
/// assert(upToDate!Third(engine, 3));
/// ---
bool upToDate(Q, E)(ref E engine, const Q.Key key) if (isQueryEngine!E && isQuery!(Q, E)) {
	auto base = &baseEngine(engine);
	revalidateIfAlone(*base);
	immutable queryEntity = find!Q(*base, key);
	return queryEntity != ecrs.registry.invalidEntity && reusableUnchecked(*base, queryEntity);
}

/// Demands `Q` for every key in `keys`, fanning work across `engine.workers` when available and flushing withheld reports in deterministic `keys` order.
/// Must be called outside any active query; returns false if an allocation was refused (`engine.refused`).
///
/// Params:
///   Q = Query type conforming to `isQuery!(Q, E)`.
///   E = `QueryEngine` or offset-0 host wrapper type.
///   engine = Target engine.
///   keys = Keys to demand.
///
/// Returns: True if no allocation refusal occurred.
///
/// Examples:
/// ---
/// static import bc.threadpool;
/// static import ecrs.context;
/// static import ecrs.query.types;
/// struct Twice {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return 2 * key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// engine.workers = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(engine.workers);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable int[3] keys = [1, 2, 3];
/// assert(demandEach!Twice(engine, keys[]));
/// assert(*query!Twice(engine, 3) == 6);
/// ---
bool demandEach(Q, E)(ref E engine, const(Q.Key)[] keys) @trusted if (isQueryEngine!E && isQuery!(Q, E)) {
	auto base = &baseEngine(engine);
	assert(runsNoQuery(*base), "cannot call demandEach inside an active query");
	revalidateIfAlone(*base);
	immutable workers = base.workers is null ? 1 : bc.threadpool.workerCount(base.workers);
	bool serially() {
		foreach (key; keys)
			if (query!Q(engine, key) is null && core.atomic.atomicLoad(bc.platform.asShared(base.refused))) return false;
		return !core.atomic.atomicLoad(bc.platform.asShared(base.refused));
	}
	if (workers < 2 || keys.length < 2) return serially();
	immutable count = keys.length < workers * sharesPerWorker ? keys.length : workers * sharesPerWorker;
	mixin fp.pointer.allocateOnStack!(Share!Q, "shares", "count");
	auto gaveUp = fp.dynarray.create!bool(keys.length);
	scope(exit) fp.dynarray.free(gaveUp);
	if (gaveUp.isNull) return serially();
	auto gaveUpSlice = fp.dynarray.slice(gaveUp);
	foreach (i; 0 .. count) {
		immutable from = keys.length * i / count;
		immutable to = keys.length * (i + 1) / count;
		assert(from <= to, "batch share range is non-inverted");
		assert(to <= keys.length, "batch share stays within keys");
		shares[i] = Share!Q(keys[from .. to], gaveUpSlice[from .. to]);
	}
	gaveUpSlice[0 .. keys.length] = true;
	cast(void) ecrs.schedules.parallel!(demandShare!(Q, E))(engine, base.workers, shares[0 .. count]);
	foreach (i, ref key; keys) {
		if (gaveUp[i]) {
			if (query!Q(engine, key) is null && core.atomic.atomicLoad(bc.platform.asShared(base.refused))) return false;
		} else {
			immutable queryEntity = find!Q(*base, key);
			if (queryEntity != ecrs.registry.invalidEntity) flushWithheld(*base, queryEntity);
		}
	}
	return !core.atomic.atomicLoad(bc.platform.asShared(base.refused));
}


// --- helpers -----------------------------------------------------------------

private void revalidateIfAlone(ref QueryEngine engine) {
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.staleQueued)) == 0 || !tryRunAlone(engine)) return;
	joinDemand(engine);
	cast(void) revalidateStale(engine);
	leaveDemand(engine);
	core.atomic.atomicStore(bc.platform.asShared(engine.demandsBlocked), false);
}

private bool applyEdge(ref QueryEngine engine, ecrs.registry.EntityId from, ecrs.registry.EntityId queryEntity, bool added) {
	assert(from != ecrs.registry.invalidEntity, "edge source entity is valid");
	assert(queryEntity != ecrs.registry.invalidEntity, "edge target query entity is valid");
	if (added && !ecrs.context.hasComponent!(ecrs.query.components.ReadBy)(*engine.store, from)) {
		beginExclusive(engine);
		immutable made = ecrs.context.ensureComponent!(ecrs.query.components.ReadBy)(*engine.store, from) !is null;
		endExclusive(engine);
		if (!made) return false;
	}
	auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, from);
	bc.spinlock.lockForWriting(*lock);
	scope(exit) bc.spinlock.unlockForWriting(*lock);
	auto list = ecrs.context.findForWriting!(ecrs.query.components.ReadBy)(*engine.store, from);
	assert(!added || list !is null, "ReadBy list exists before adding edge");
	if (added) return fp.dynarray.pushBack(list.related, queryEntity);
	if (list is null) return true;
	auto items = fp.dynarray.slice(list.related);
	foreach (i, existing; items) {
		if (existing == queryEntity) {
			items[i] = items[$ - 1];
			cast(void) fp.dynarray.removeLast(list.related);
			break;
		}
	}
	return true;
}

private enum size_t parallelEdges = 4096;

private struct BuildShare {
	const(ecrs.registry.EntityId)[] queries;
	const(ecrs.registry.EntityId)[][] reads;
	uint[] counts;
	ecrs.query.components.ReadBy*[] lists;
	size_t part;
	size_t parts;
}

private bool buildShare(ref QueryEngine engine, ref BuildShare share) @trusted {
	assert(share.part < share.parts, "partition index stays below partition count");
	assert(share.queries.length == share.reads.length, "queries and reads slices match");
	assert(share.counts.length == share.lists.length, "counts and lists slices match");
	foreach (i; 0 .. share.queries.length) {
		foreach (dependency; share.reads[i])
			if (dependency != ecrs.registry.invalidEntity && dependency % share.parts == share.part)
				++share.counts[dependency];
	}
	for (size_t entityIndex = share.part; entityIndex < share.counts.length; entityIndex += share.parts) {
		if (share.counts[entityIndex] == 0) continue;
		auto list = ecrs.context.ensureComponent!(ecrs.query.components.ReadBy)(*engine.store, cast(ecrs.registry.EntityId) entityIndex);
		immutable had = list is null ? 0 : fp.dynarray.size(list.related);
		if (list is null || fp.dynarray.growToSize(list.related, had + share.counts[entityIndex]) is null) return false;
		share.lists[entityIndex] = list;
		share.counts[entityIndex] = cast(uint) had;
	}
	foreach (i, queryEntity; share.queries) {
		foreach (dependency; share.reads[i])
			if (dependency != ecrs.registry.invalidEntity && dependency % share.parts == share.part)
				share.lists[dependency].related[share.counts[dependency]++] = queryEntity;
	}
	for (size_t entityIndex = share.part; entityIndex < share.counts.length; entityIndex += share.parts)
		assert(share.lists[entityIndex] is null || share.counts[entityIndex] == fp.dynarray.size(share.lists[entityIndex].related), "edge list filled to sized length");
	return true;
}

private bool runBuildShares(ref QueryEngine engine, const(ecrs.registry.EntityId)[] queries, const(ecrs.registry.EntityId)[][] reads, ref fp.dynarray.DynamicArray!BuildShare shares, size_t total, size_t bound) @trusted {
	auto counts = fp.pointer.allocate!uint(bound);
	auto lists = fp.pointer.allocate!(ecrs.query.components.ReadBy*)(bound);
	scope(exit) {
		fp.pointer.free(counts);
		fp.pointer.free(lists);
	}
	if (bound && (counts is null || lists is null)) return false;
	counts[0 .. bound] = 0;
	lists[0 .. bound] = null;
	immutable workers = engine.workers is null ? 1 : bc.threadpool.workerCount(engine.workers);
	immutable reserved = total >= parallelEdges && workers >= 2 && ecrs.context.reserveConcurrentAdds!(ecrs.query.components.ReadBy)(*engine.store, total);
	if (reserved && !fp.dynarray.reserve(shares, workers)) {
		ecrs.context.cancelConcurrentAdds(*engine.store);
	} else if (reserved) {
		foreach (worker; 0 .. workers)
			cast(void) fp.dynarray.pushBack(shares, BuildShare(queries, reads, counts[0 .. bound], lists[0 .. bound], worker, workers));
		immutable ok = ecrs.schedules.concurrentWrites(engine, ecrs.schedules.parallel!buildShare(engine.workers, fp.dynarray.slice(shares)));
		engine.edgesMissing = !ok;
		return ok;
	}
	auto single = BuildShare(queries, reads, counts[0 .. bound], lists[0 .. bound], 0, 1);
	immutable ok = buildShare(engine, single);
	engine.edgesMissing = !ok;
	return ok;
}

private void recordEdges(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ecrs.registry.EntityId[] before) @trusted {
	if (!engine.trackDependencies || core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing))) return;
	auto currentReads = fp.dynarray.slice(ecrs.context.getComponent!(ecrs.query.components.Reads)(*engine.store, queryEntity).related);
	enum EdgeDelta : ubyte { drop, add }
	bool ok = true;
	void edge(ecrs.registry.EntityId from, EdgeDelta delta) {
		if (ok && from != ecrs.registry.invalidEntity) ok = applyEdge(engine, from, queryEntity, delta == EdgeDelta.add);
	}
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) sorted;
	scope(exit) fp.dynarray.free(sorted);
	if (before.length == 0) {
		foreach (dependency; currentReads) edge(dependency, EdgeDelta.add);
	} else if (currentReads.length && !fp.dynarray.concatenate(sorted, currentReads)) {
		ok = false;
	} else {
		auto after = fp.dynarray.slice(sorted);
		std.algorithm.sorting.sort(before);
		std.algorithm.sorting.sort(after);
		size_t i = 0;
		size_t j = 0;
		while (i < before.length || j < after.length) {
			immutable dropped = j == after.length || (i < before.length && before[i] < after[j]);
			immutable added = !dropped && (i == before.length || after[j] < before[i]);
			immutable target = dropped ? before[i] : after[j];
			if (dropped || added) edge(target, added ? EdgeDelta.add : EdgeDelta.drop);
			while (i < before.length && before[i] == target) ++i;
			while (j < after.length && after[j] == target) ++j;
		}
	}
	if (!ok) core.atomic.atomicStore(bc.platform.asShared(engine.edgesMissing), true);
	foreach (i; 1 .. before.length) assert(!ok || before[i - 1] <= before[i], "previous reads sorted");
}

private void removeProduced(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto outputs = &ecrs.context.getForWriting!(ecrs.query.components.Outputs)(*engine.store, queryEntity);
	if (fp.dynarray.size(outputs.items) == 0) return;
	beginExclusive(engine);
	foreach (item; fp.dynarray.slice(outputs.items)) {
		assert(item.strip !is null, "output strip callback is non-null");
		item.strip(*engine.store, item.entity, item.component, queryEntity);
	}
	endExclusive(engine);
	fp.dynarray.clear(outputs.items);
	assert(fp.dynarray.size(outputs.items) == 0, "all produced outputs removed");
}

private size_t hashProduced(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "cannot hash outputs of invalidEntity");
	ulong digest = 0xcbf29ce484222325UL;
	foreach (item; fp.dynarray.slice(ecrs.context.getComponent!(ecrs.query.components.Outputs)(*engine.store, queryEntity).items)) {
		digest = fp.algorithms.combine(digest, item.entity);
		digest = fp.algorithms.combine(digest, item.component);
		auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, item.entity);
		bc.spinlock.lockForReading(*lock);
		digest = fp.algorithms.combine(digest, item.hash(*engine.store, item.entity, item.component, queryEntity));
		bc.spinlock.unlockForReading(*lock);
	}
	return cast(size_t) digest;
}

private void removeCreated(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, size_t keep) {
	auto createdList = &ecrs.context.getForWriting!(ecrs.query.components.CreatedEntities)(*engine.store, queryEntity);
	if (fp.dynarray.size(createdList.related) <= keep) return;
	beginExclusive(engine);
	while (fp.dynarray.size(createdList.related) > keep && ecrs.context.removeEntity(*engine.store, *fp.dynarray.back(createdList.related)))
		cast(void) fp.dynarray.removeLast(createdList.related);
	endExclusive(engine);
	assert(fp.dynarray.size(createdList.related) >= keep, "kept entities survived removal");
}

private void clearOwnReports(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (engine.reportHooks !is null && engine.reportHooks.clearOwn !is null)
		engine.reportHooks.clearOwn(engine, queryEntity);
}

private void emitAll(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, bool below) {
	assert(queryEntity != ecrs.registry.invalidEntity, "cannot emit reports for invalidEntity");
	immutable hasOwn = hasOwnReports(engine, queryEntity);
	immutable withhold = deferringReports || engine.settling;
	core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*engine.store, queryEntity).reportsDeferred), withhold && (below || hasOwn));
	if (withhold) return;
	assert(!core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*engine.store, queryEntity).reportsDeferred)), "reportsDeferred cleared when emitting");
	if (hasOwn && engine.reportHooks !is null && engine.reportHooks.emitOwn !is null)
		engine.reportHooks.emitOwn(engine, queryEntity);
}

// bounded: `engine.depthLimit`, past which no query runs
private void flushWithheld(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto running = ecrs.context.findComponent!(ecrs.query.components.Claim)(*engine.store, queryEntity);
	if (running is null || !core.atomic.cas(&bc.platform.asShared(running.reportsDeferred), true, false)) return;
	immutable count = fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.components.ReportingReads)(*engine.store, queryEntity).related);
	foreach (i; 0 .. count)
		flushWithheld(engine, ecrs.context.getComponent!(ecrs.query.components.ReportingReads)(*engine.store, queryEntity).related[i]);
	emitAll(engine, queryEntity, false);
}

private bool rehashIfStale(Q)(ref TableState!Q table) {
	if (!table.stale) return true;
	if (!fp.hashtable.rehash(ByQueryKey!Q(), table.table, 0, fp.hashtable.KeyUniqueness.deduplicate)) return false;
	table.stale = false;
	assert(fp.hashtable.validateInvariants(ByQueryKey!Q(), table.table), "rehashed query table satisfies invariants");
	return true;
}

private ecrs.registry.EntityId lookup(Q)(ref const TableState!Q table, ref const Q.Key key) @trusted {
	const(TableEntry!Q)* found = null;
	if (!table.stale) {
		immutable position = fp.hashtable.positionOf(ByQueryKey!Q(), table.table, key);
		if (position != fp.pointer.notFound) found = table.table.ptr + position;
	} else {
		foreach (stored; fp.hashtable.occupied(table.table)) {
			if (stored.query != ecrs.registry.invalidEntity && keysEqual!Q(stored.key, key)) {
				found = stored;
				break;
			}
		}
	}
	assert(found is null || keysEqual!Q(found.key, key), "lookup matched expected key");
	return found is null ? ecrs.registry.invalidEntity : found.query;
}

private bool appendDescription(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref fp.string.String output) @trusted {
	assert(ecrs.context.hasComponent!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity), "entity carries matching QueryKey");
	immutable before = fp.string.size(output);
	if (!fp.string.concatenate(output, __traits(identifier, Q))) return false;
	assert(fp.string.size(output) > before, "query name appended");
	auto key = &ecrs.context.getComponent!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity).key;
	static if (__traits(hasMember, Q, "describeKey")) {
		return Q.describeKey(*key, output);
	} else static if (__traits(isIntegral, Q.Key)) {
		if (!fp.string.append(output, '(')) return false;
		static if (__traits(isUnsigned, Q.Key)) {
			if (!fp.string.numbers.appendUnsigned(output, cast(ulong) *key)) return false;
		} else {
			if (!fp.string.numbers.appendSigned(output, cast(long) *key)) return false;
		}
		return fp.string.append(output, ')');
	} else {
		return true;
	}
}

private QueryTable!Q* tableFor(Q)(ref QueryEngine engine) @trusted {
	if (auto table = ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store)) return table;
	beginExclusive(engine);
	scope(exit) endExclusive(engine);
	if (auto raced = ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store)) return raced;
	auto fresh = fp.hashtable.create!(TableEntry!Q)();
	if (fresh.isNull) return null;
	auto table = ecrs.context.addSingleton!(QueryTable!Q)(*engine.store);
	if (table is null) {
		fp.hashtable.free(fresh);
		return null;
	}
	bc.monitor.write(table.state).value.table = fresh;
	assert(ecrs.context.findSingletonForWriting!(QueryTable!Q)(*engine.store) is table, "singleton query table registered");
	return table;
}

private void noteStale(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	Q.onStale(hostEngine!E(engine), ecrs.context.getComponent!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity).key);
}

private bool addSpareQuery(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(ecrs.context.inExclusive(*engine.store), "spare query creation runs inside exclusive section");
	assert(queryEntity != ecrs.registry.invalidEntity, "spare query entity is valid");
	assert(!ecrs.context.hasComponent!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity), "spare entity does not already hold QueryKey");
	auto store = engine.store;
	auto info = ecrs.context.addComponent!(ecrs.query.components.QueryKey!Q)(*store, queryEntity) is null ? null : ecrs.context.addComponent!(ecrs.query.components.Hooks)(*store, queryEntity);
	static if (__traits(hasMember, Q, "onStale")) enum stale = &noteStale!(Q, E);
	else enum ecrs.query.components.StaleFunction stale = null;
	if (info !is null) *info = ecrs.query.components.Hooks(&bringUpToDate!(Q, E), &reset!Q, &appendDescription!Q, stale);
	immutable attachedHost = engine.reportHooks is null || engine.reportHooks.attachOwn is null || engine.reportHooks.attachOwn(*store, queryEntity);
	if (info !is null
		&& attachedHost
		&& ecrs.context.addComponent!(ecrs.query.components.ChangedAt)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.Verification)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.Reads)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.ReportingReads)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.Outputs)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.CreatedEntities)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.Claim)(*store, queryEntity) !is null
		&& ecrs.context.addComponent!(ecrs.query.components.QueryValue!Q)(*store, queryEntity) !is null)
		return true;
	cast(void) ecrs.context.removeEntity(*store, queryEntity);
	return false;
}

private enum size_t maxSpares = 4096;

private ecrs.registry.EntityId findOrAdd(Q, E)(ref QueryEngine engine, ref const Q.Key key) @trusted {
	immutable found = find!Q(engine, key);
	if (found != ecrs.registry.invalidEntity) return found;
	auto table = tableFor!Q(engine);
	if (table is null) return ecrs.registry.invalidEntity;
	for (;;) {
		size_t count;
		{
			auto guard = bc.monitor.write(table.state);
			if (!rehashIfStale!Q(guard.value)) return ecrs.registry.invalidEntity;
			immutable raced = lookup!Q(guard.value, key);
			if (raced != ecrs.registry.invalidEntity) return raced;
			if (fp.dynarray.size(guard.value.spareQueries.related) != 0) {
				immutable queryEntity = *fp.dynarray.back(guard.value.spareQueries.related);
				assert(queryEntity != ecrs.registry.invalidEntity, "spare query entity is live");
				ecrs.context.getForWriting!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity).key = key;
				if (auto dead = fp.hashtable.find(ByQueryKey!Q(), guard.value.table, key)) dead.related[0] = queryEntity;
				else if (fp.hashtable.insert(ByQueryKey!Q(), guard.value.table, TableEntry!Q([queryEntity], key)) is null) return ecrs.registry.invalidEntity;
				cast(void) fp.dynarray.removeLast(guard.value.spareQueries.related);
				assert(lookup!Q(guard.value, key) == queryEntity, "inserted query entity is findable by key");
				return queryEntity;
			}
			immutable last = guard.value.lastSpareBatch;
			count = last == 0 ? 1 : (2 * last < maxSpares ? 2 * last : maxSpares);
			assert(count >= 1, "spare batch is positive");
			assert(count <= maxSpares, "spare batch stays within maxSpares");
			guard.value.lastSpareBatch = count;
		}
		if (!allocateSpareBatch!(Q, E)(engine, table, count)) return ecrs.registry.invalidEntity;
	}
}

private bool allocateSpareBatch(Q, E)(ref QueryEngine engine, QueryTable!Q* table, size_t count) @trusted {
	beginExclusive(engine);
	immutable first = ecrs.context.addEntities(*engine.store, count);
	size_t made = 0;
	{
		auto spares = bc.monitor.write(table.state);
		for (; first != ecrs.registry.invalidEntity && made < count; ++made) {
			immutable queryEntity = cast(ecrs.registry.EntityId) (first + made);
			if (!addSpareQuery!(Q, E)(engine, queryEntity)) break;
			if (!fp.dynarray.pushBack(spares.value.spareQueries.related, queryEntity)) {
				cast(void) ecrs.context.removeEntity(*engine.store, queryEntity);
				break;
			}
		}
	}
	if (first != ecrs.registry.invalidEntity) {
		foreach (unused; made + 1 .. count)
			cast(void) ecrs.context.removeEntity(*engine.store, cast(ecrs.registry.EntityId) (first + unused));
	}
	endExclusive(engine);
	return made != 0;
}

private bool reportChain(ref QueryEngine engine, EngineErrorKind kind, size_t from) {
	assert(from < fp.dynarray.size(local.stack), "cycle chain start is within active stack");
	if (engine.reportHooks is null || engine.reportHooks.recordEngineError is null) return true;
	fp.string.String detail;
	scope(exit) fp.string.free(detail);
	bool built = true;
	auto stack = local.stack;
	foreach (frame; stack[from .. fp.dynarray.size(stack)]) {
		built = built && ecrs.context.getComponent!(ecrs.query.components.Hooks)(*engine.store, frame.query).appendDescription(engine, frame.query, detail)
			&& fp.string.concatenate(detail, " -> ");
	}
	immutable head = stack[from].query;
	built = built && ecrs.context.getComponent!(ecrs.query.components.Hooks)(*engine.store, head).appendDescription(engine, head, detail);
	if (!built) {
		fail(engine);
		return false;
	}
	if (engine.reportHooks.recordEngineError(engine, kind, fp.string.slice(detail))) return true;
	fail(engine);
	return false;
}

private void reportDepth(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(fp.dynarray.size(local.stack) >= engine.depthLimit, "depth limit reached before reporting");
	assert(queryEntity != ecrs.registry.invalidEntity, "depth limit reached at valid query entity");
	if (engine.reportHooks is null || engine.reportHooks.recordEngineError is null) return;
	fp.string.String detail;
	scope(exit) fp.string.free(detail);
	if (!ecrs.context.getComponent!(ecrs.query.components.Hooks)(*engine.store, queryEntity).appendDescription(engine, queryEntity, detail)) {
		fail(engine);
		return;
	}
	if (!engine.reportHooks.recordEngineError(engine, EngineErrorKind.depthLimit, fp.string.slice(detail)))
		fail(engine);
}

private bool dependenciesUnchanged(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref bool withheld, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting) {
	immutable verified = ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity).revision;
	assert(verified != 0, "checking dependencies of a previously verified query");
	assert(verified <= engine.revision, "verified revision does not exceed current revision");
	immutable count = fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.components.Reads)(*engine.store, queryEntity).related);
	foreach (i; 0 .. count) {
		immutable dependency = ecrs.context.getComponent!(ecrs.query.components.Reads)(*engine.store, queryEntity).related[i];
		auto info = ecrs.context.findComponent!(ecrs.query.components.Hooks)(*engine.store, dependency);
		if (info !is null) {
			if (!info.bringUpToDate(engine, dependency)) return false;
			withheld = withheld || core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*engine.store, dependency).reportsDeferred));
			if (core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, dependency).reports)) && !fp.dynarray.pushBack(reporting, dependency))
				return false;
		}
		auto changed = ecrs.context.findComponent!(ecrs.query.components.ChangedAt)(*engine.store, dependency);
		if (changed !is null && core.atomic.atomicLoad(bc.platform.asShared(changed.revision)) > verified) return false;
		assert(changed is null || core.atomic.atomicLoad(bc.platform.asShared(changed.revision)) <= engine.revision, "entity revision does not exceed current revision");
	}
	return true;
}

private bool reusableUnchecked(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "reusableUnchecked requires a valid query entity");
	auto verified = &ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity);
	immutable state = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
	return (state >> 1) != 0 && (state & 1) == 0
		&& !core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing)) && !ecrs.context.hasComponent!(ecrs.query.components.InCycle)(*engine.store, queryEntity);
}

private bool reusableSilently(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	return reusableUnchecked(engine, queryEntity) && !core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity).reportsBelow));
}

private bool tryReuseSilently(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.edgesMissing)) || ecrs.context.hasComponent!(ecrs.query.components.InCycle)(*engine.store, queryEntity))
		return false;
	auto verified = &ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity);
	if (core.atomic.atomicLoad(bc.platform.asShared(verified.reports)) || core.atomic.atomicLoad(bc.platform.asShared(verified.reportsBelow)))
		return false;
	immutable current = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
	if ((current >> 1) == 0 || (current & 1) != 0) return false;
	return core.atomic.cas(&bc.platform.asShared(verified.state), current, packVerification(engine.revision));
}

private void markVerified(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting) {
	assert(engine.revision != 0, "cannot verify in revision 0");
	auto verified = &ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity);
	auto list = &ecrs.context.getForWriting!(ecrs.query.components.ReportingReads)(*engine.store, queryEntity).related;
	auto old = *list;
	*list = reporting;
	reporting = old;
	old = typeof(old).init;
	immutable below = fp.dynarray.size(*list) != 0;
	immutable reports = below || hasOwnReports(engine, queryEntity);
	immutable flipped = reports != core.atomic.atomicLoad(bc.platform.asShared(verified.reports));
	core.atomic.atomicStore(bc.platform.asShared(verified.reportsBelow), below);
	core.atomic.atomicStore(bc.platform.asShared(verified.reports), reports);
	if (flipped) markReadersStale(engine, queryEntity);
	core.atomic.atomicStore(bc.platform.asShared(verified.state), packVerification(engine.revision));
	assert(core.atomic.atomicLoad(bc.platform.asShared(verified.reports)) == reports, "reports flag matches verification");
}

private void clearProvisional(ref QueryEngine engine, ecrs.registry.EntityId produced) {
	if (!ecrs.context.hasComponent!(ecrs.query.components.ProvisionalOn)(*engine.store, produced)) return;
	beginExclusive(engine);
	immutable removed = ecrs.context.removeComponent!(ecrs.query.components.ProvisionalOn)(*engine.store, produced);
	endExclusive(engine);
	if (removed) core.atomic.atomicOp!"-="(bc.platform.asShared(engine.provisionalCount), 1);
	assert(!ecrs.context.hasComponent!(ecrs.query.components.ProvisionalOn)(*engine.store, produced), "ProvisionalOn component removed");
}

private bool settleProvisional(ref QueryEngine engine, ref Frame self, size_t index, bool fallbackHeld) {
	if (!self.usedAsHead) return true;
	assert(self.head == notRunning || self.head <= index, "provisional head is at or below current frame");
	bool moved = true;
	immutable lower = self.head < index;
	foreach (produced; fp.dynarray.slice(self.provisional)) {
		if (fallbackHeld && lower && moved) {
			ecrs.context.getForWriting!(ecrs.query.components.ProvisionalOn)(*engine.store, produced).head = local.stack[self.head].query;
			if (fp.dynarray.pushBack(local.stack[self.head].provisional, produced)) continue;
			moved = false;
		}
		clearProvisional(engine, produced);
		if (!fallbackHeld || lower) ecrs.context.getComponent!(ecrs.query.components.Hooks)(*engine.store, produced).reset(engine, produced);
	}
	fp.dynarray.free(self.provisional);
	return moved;
}

private bool markCycle(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref Frame self, size_t index) {
	assert(self.query == queryEntity, "markCycle matches frame query");
	if (self.head < index) {
		auto head = &local.stack[self.head];
		beginExclusive(engine);
		immutable hadProvisional = ecrs.context.hasComponent!(ecrs.query.components.ProvisionalOn)(*engine.store, queryEntity);
		auto mark = ecrs.context.ensureComponent!(ecrs.query.components.ProvisionalOn)(*engine.store, queryEntity);
		endExclusive(engine);
		if (mark is null) return false;
		if (!hadProvisional) core.atomic.atomicOp!"+="(bc.platform.asShared(engine.provisionalCount), 1);
		mark.head = head.query;
		if (!fp.dynarray.pushBack(head.provisional, queryEntity)) {
			clearProvisional(engine, queryEntity);
			return false;
		}
	}
	immutable tagged = ecrs.context.hasComponent!(ecrs.query.components.InCycle)(*engine.store, queryEntity);
	if (self.cycle == tagged) return true;
	beginExclusive(engine);
	scope(exit) endExclusive(engine);
	if (self.cycle) return ecrs.context.addComponent!(ecrs.query.components.InCycle)(*engine.store, queryEntity) !is null;
	cast(void) ecrs.context.removeComponent!(ecrs.query.components.InCycle)(*engine.store, queryEntity);
	return true;
}

private void storeValue(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref Q.Value value, bool fresh) {
	auto store = engine.store;
	auto stored = &ecrs.context.getForWriting!(ecrs.query.components.QueryValue!Q)(*store, queryEntity);
	if (!engine.trackDependencies) {
		fp.lifecycle.moveInto(stored.value, value);
		core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getForWriting!(ecrs.query.components.ChangedAt)(*store, queryEntity).revision), engine.revision);
		return;
	}
	immutable hash = hashProduced(engine, queryEntity);
	auto outputs = &ecrs.context.getForWriting!(ecrs.query.components.Outputs)(*store, queryEntity);
	bool changed = fresh || outputs.hash != hash;
	outputs.hash = hash;
	if (fresh || !valuesEqual!Q(stored.value, value)) {
		fp.lifecycle.moveInto(stored.value, value);
		changed = true;
	} else {
		fp.lifecycle.endLifetime(value);
	}
	if (!changed) return;
	core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getForWriting!(ecrs.query.components.ChangedAt)(*store, queryEntity).revision), engine.revision);
	markReadersStale(engine, queryEntity);
}

private void clearBeforeExecute(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto store = engine.store;
	immutable hasOutputs = fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.components.Outputs)(*store, queryEntity).items) != 0;
	immutable hasProvisional = ecrs.context.hasComponent!(ecrs.query.components.ProvisionalOn)(*store, queryEntity);
	if (hasOutputs || hasProvisional) {
		beginExclusive(engine);
		if (hasOutputs) removeProduced(engine, queryEntity);
		if (hasProvisional) clearProvisional(engine, queryEntity);
		endExclusive(engine);
	}
	clearOwnReports(engine, queryEntity);
}

private bool checkCycleFallback(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, ref const Q.Key key, bool usedAsHead) {
	static if (__traits(hasMember, Q, "cycleFallback")) {
		if (!usedAsHead) return true;
		auto assumed = Q.cycleFallback(hostEngine!E(engine), key);
		immutable held = valuesEqual!Q(ecrs.context.getComponent!(ecrs.query.components.QueryValue!Q)(*engine.store, queryEntity).value, assumed);
		fp.lifecycle.endLifetime(assumed);
		return held;
	} else {
		return true;
	}
}

private bool execute(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	auto store = engine.store;
	assert(frameOf(engine, queryEntity) == notRunning, "cannot execute a query already on this stack");
	assert(core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*store, queryEntity).owner)) == local.self, "executing query claimed by this thread");
	clearBeforeExecute(engine, queryEntity);
	auto dependencies = &ecrs.context.getForWriting!(ecrs.query.components.Reads)(*store, queryEntity);
	auto before = dependencies.related;
	dependencies.related = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
	scope(exit) fp.dynarray.free(before);
	immutable fresh = ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity).revision == 0;

	Frame pushed;
	pushed.query = queryEntity;
	if (!fp.dynarray.pushBack(local.stack, pushed)) {
		dependencies.related = before;
		before = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
		fail(engine);
		reset!Q(engine, queryEntity);
		return false;
	}
	auto running = &ecrs.context.getForWriting!(ecrs.query.components.Claim)(*store, queryEntity);
	immutable ownFrame = fp.dynarray.size(local.stack) - 1;
	running.frame = ownFrame;
	auto key = ecrs.context.getComponent!(ecrs.query.components.QueryKey!Q)(*store, queryEntity).key;
	auto value = Q.compute(hostEngine!E(engine), key);
	assert(fp.dynarray.size(local.stack) == ownFrame + 1, "query frame remains on top when compute returns");
	assert(fp.dynarray.back(local.stack).query == queryEntity, "top frame matches executed query");
	auto topSlot = fp.dynarray.back(local.stack);
	auto frame = *topSlot;
	*topSlot = Frame.init;
	scope(exit) {
		fp.dynarray.free(frame.reporting);
		freeFallbacks(frame.fallbacks);
	}
	cast(void) fp.dynarray.removeLast(local.stack);
	running = &ecrs.context.getForWriting!(ecrs.query.components.Claim)(*store, queryEntity);
	running.frame = notRunning;
	immutable index = fp.dynarray.size(local.stack);

	if (frame.refused) {
		dependencies = &ecrs.context.getForWriting!(ecrs.query.components.Reads)(*store, queryEntity);
		fp.dynarray.free(dependencies.related);
		dependencies.related = before;
		before = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
		fp.lifecycle.endLifetime(value);
		cast(void) settleProvisional(engine, frame, index, false);
		reset!Q(engine, queryEntity);
		return false;
	}
	assert(frame.query == queryEntity, "popped frame matches query");
	assert(index == ownFrame, "stack depth matches saved frame index");
	removeCreated(engine, queryEntity, frame.created);
	recordEdges(engine, queryEntity, fp.dynarray.slice(before));
	storeValue!Q(engine, queryEntity, value, fresh);

	immutable fallbackHeld = checkCycleFallback!(Q, E)(engine, queryEntity, key, frame.usedAsHead);
	if (!settleProvisional(engine, frame, index, fallbackHeld) || !markCycle(engine, queryEntity, frame, index)) {
		fail(engine);
		reset!Q(engine, queryEntity);
		return false;
	}
	emitAll(engine, queryEntity, frame.reportsDeferredBelow);
	markVerified(engine, queryEntity, frame.reporting);
	assert(verifiedRevision(ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity)) == engine.revision, "executed query verified in current revision");
	assert(!ecrs.context.hasComponent!(ecrs.query.components.ProvisionalOn)(*store, queryEntity) || frame.head < index, "provisional query rests on lower cycle head");
	return true;
}

private bool flushReusedReports(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(verifiedRevision(ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity)) == engine.revision, "reused query verified in current revision");
	if (!deferringReports && !engine.settling) flushWithheld(engine, queryEntity);
	return true;
}

private bool bringUpToDate(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (frameOf(engine, queryEntity) != notRunning) return false;
	auto store = engine.store;
	if (verifiedRevision(ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity)) == engine.revision)
		return flushReusedReports(engine, queryEntity);
	if (tryReuseSilently(engine, queryEntity)) return true;
	auto running = &ecrs.context.getComponent!(ecrs.query.components.Claim)(*store, queryEntity);
	bool claimed = false;
	for (;;) {
		if (verifiedRevision(ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity)) == engine.revision)
			return flushReusedReports(engine, queryEntity);
		if (core.atomic.atomicLoad(bc.platform.asShared(running.owner)) == local.self) break;
		if (core.atomic.cas(&bc.platform.asShared(running.owner), 0u, local.self)) {
			claimed = true;
			break;
		}
		if (!waitForRunner(engine, queryEntity)) return false;
	}
	scope(exit) if (claimed) core.atomic.atomicStore(bc.platform.asShared(running.owner), 0u);
	if (verifiedRevision(ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity)) == engine.revision)
		return flushReusedReports(engine, queryEntity);
	if (reusableSilently(engine, queryEntity)) {
		emitAll(engine, queryEntity, false);
		core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity).state), packVerification(engine.revision));
		return true;
	}
	return validateOrExecute!(Q, E)(engine, queryEntity, claimed);
}

private bool validateOrExecute(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, bool claimed) {
	auto store = engine.store;
	if (local.depth >= engine.depthLimit) {
		if (deferringReports) {
			abandon(engine);
			return false;
		}
		reportDepth(engine, queryEntity);
		return false;
	}
	assert(local.depth < engine.depthLimit, "validation stays below depth limit");
	++local.depth;
	scope(exit) --local.depth;
	if (reusableUnchecked(engine, queryEntity)) {
		bool withheld;
	withheld = false;
		for (size_t i = 0; i < fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.components.ReportingReads)(*store, queryEntity).related); ++i) {
			immutable dependency = ecrs.context.getComponent!(ecrs.query.components.ReportingReads)(*store, queryEntity).related[i];
			if (!ecrs.context.getComponent!(ecrs.query.components.Hooks)(*store, dependency).bringUpToDate(engine, dependency)) return false;
			withheld = withheld || core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*store, dependency).reportsDeferred));
		}
		emitAll(engine, queryEntity, withheld);
		core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity).state), packVerification(engine.revision));
		return true;
	}
	bool withheld;
	withheld = false;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting;
	scope(exit) fp.dynarray.free(reporting);
	if (ecrs.context.getComponent!(ecrs.query.components.Verification)(*store, queryEntity).revision == 0
		|| ecrs.context.hasComponent!(ecrs.query.components.InCycle)(*store, queryEntity)
		|| !dependenciesUnchanged(engine, queryEntity, withheld, reporting))
		return execute!(Q, E)(engine, queryEntity);
	assert(claimed || core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*store, queryEntity).owner)) == local.self, "verified query is owned by this thread");
	emitAll(engine, queryEntity, withheld);
	markVerified(engine, queryEntity, reporting);
	return true;
}

private void reset(Q)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(frameOf(engine, queryEntity) == notRunning, "cannot reset a running query");
	assert(ecrs.context.hasComponent!(ecrs.query.components.QueryValue!Q)(*engine.store, queryEntity), "reset target holds QueryValue");
	removeProduced(engine, queryEntity);
	removeCreated(engine, queryEntity, 0);
	clearOwnReports(engine, queryEntity);
	clearProvisional(engine, queryEntity);
	auto stored = &ecrs.context.getForWriting!(ecrs.query.components.QueryValue!Q)(*engine.store, queryEntity);
	fp.lifecycle.endLifetime(stored.value);
	stored.value = Q.Value.init;
	core.atomic.atomicStore(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity).state), ulong(0));
	markReadersStale(engine, queryEntity);
	assert(fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.components.Outputs)(*engine.store, queryEntity).items) == 0, "reset cleared outputs");
}

private const(Q.Value)* cycle(Q, E)(ref QueryEngine engine, ecrs.registry.EntityId queryEntity, size_t headFrame) {
	assert(fp.dynarray.size(local.stack) > 0, "cycle stack is non-empty");
	assert(headFrame < fp.dynarray.size(local.stack), "cycle head index is within stack");
	assert(local.stack[headFrame].query == queryEntity, "cycle head frame runs queryEntity");
	immutable top = fp.dynarray.size(local.stack) - 1;
	foreach (ref frame; local.stack[headFrame .. top + 1]) frame.cycle = true;
	if (!read(engine, queryEntity)) return null;
	static if (__traits(hasMember, Q, "cycleFallback")) {
		auto slot = fp.pointer.allocate!(Q.Value)(1);
		if (slot is null) {
			fail(engine);
			return null;
		}
		*slot = Q.cycleFallback(hostEngine!E(engine), ecrs.context.getComponent!(ecrs.query.components.QueryKey!Q)(*engine.store, queryEntity).key);
		if (!fp.dynarray.pushBack(local.stack[top].fallbacks, FallbackSlot(slot, &freeFallback!(Q.Value)))) {
			fp.lifecycle.endLifetime(*slot);
			fp.pointer.free(slot);
			fail(engine);
			return null;
		}
		local.stack[headFrame].usedAsHead = true;
		if (headFrame < top && headFrame < local.stack[top].head) local.stack[top].head = headFrame;
		return slot;
	} else {
		cast(void) reportChain(engine, EngineErrorKind.cycle, headFrame);
		return null;
	}
}

private const(Q.Value)* demand(Q, E)(ref QueryEngine engine, ref const Q.Key key) {
	immutable queryEntity = findOrAdd!(Q, E)(engine, key);
	if (queryEntity == ecrs.registry.invalidEntity) {
		fail(engine);
		return null;
	}
	immutable headFrame = frameOf(engine, queryEntity);
	if (headFrame != notRunning) {
		if (!deferringReports) return cycle!(Q, E)(engine, queryEntity, headFrame);
		abandon(engine);
		return null;
	}
	if (!bringUpToDate!(Q, E)(engine, queryEntity) || !read(engine, queryEntity)) return null;
	if (!runsNoQuery(engine) && core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity).reports))) {
		auto top = fp.dynarray.back(local.stack);
		immutable count = fp.dynarray.size(top.reporting);
		if ((count == 0 || top.reporting[count - 1] != queryEntity) && !fp.dynarray.pushBack(top.reporting, queryEntity)) {
			fail(engine);
			return null;
		}
	}
	if ((deferringReports || engine.settling) && !runsNoQuery(engine) && core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*engine.store, queryEntity).reportsDeferred)))
		fp.dynarray.back(local.stack).reportsDeferredBelow = true;
	return &ecrs.context.getComponent!(ecrs.query.components.QueryValue!Q)(*engine.store, queryEntity).value;
}

private struct Share(Q) {
	const(Q.Key)[] keys;
	bool[] gaveUp;
}

private bool demandShare(Q, E)(ref E engine, ref Share!Q share) {
	assert(share.keys.length == share.gaveUp.length, "share keys and outcome flags match");
	auto base = &baseEngine(engine);
	immutable outer = deferringReports;
	deferringReports = true;
	scope(exit) deferringReports = outer;
	beginReading(*base);
	scope(exit) endReading(*base);
	foreach (i, ref key; share.keys) {
		cast(void) query!Q(engine, key);
		share.gaveUp[i] = local.abandoned;
	}
	return !core.atomic.atomicLoad(bc.platform.asShared(base.refused));
}

private enum size_t sharesPerWorker = 8;


// --- tests -------------------------------------------------------------------

@system unittest {
	// Smoke test of execution: memoization, eviction, and upToDate.
	static import ecrs.query.types;
	struct Triple {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key * 3; }
	}
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = ecrs.query.types.create(store);
	scope(exit) ecrs.query.types.free(engine);
	assert(!upToDate!Triple(engine, 7), "undemanded query is not up to date");
	assert(*query!Triple(engine, 7) == 21, "query computes expected result");
	assert(upToDate!Triple(engine, 7), "demanded query is up to date");
	evict!Triple(engine, 7);
	assert(!upToDate!Triple(engine, 7), "evicted query is no longer up to date");
	assert(*query!Triple(engine, 7) == 21, "query recomputes cleanly after eviction");

	// Batch mode (`trackDependencies = false`) memoizes and detects cycles without recording Reads or Outputs.
	auto batchStore = ecrs.context.create();
	scope(exit) ecrs.context.free(batchStore);
	auto batch = ecrs.query.types.create(batchStore);
	scope(exit) ecrs.query.types.free(batch);
	batch.edgesMissing = true;
	batch.trackDependencies = false;
	struct BatchRead {
		alias Key = int;
		alias Value = int;
		static int compute(ref QueryEngine eng, int key) @nogc nothrow {
			immutable entity = ecrs.context.addEntity(*eng.store);
			cast(void) read(eng, entity);
			if (key == 0) return 10;
			const inner = query!BatchRead(eng, key - 1);
			return inner is null ? 0 : *inner + 1;
		}
	}
	assert(*query!BatchRead(batch, 3) == 13, "batch mode evaluates and memoizes nested queries");
	assert(*query!BatchRead(batch, 3) == 13, "batch mode serves memoized result");
	immutable q3 = find!BatchRead(batch, 3);
	assert(q3 != ecrs.registry.invalidEntity, "batch query entity exists");
	assert(fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.components.Reads)(batchStore, q3).related) == 0, "batch mode skips Reads recording");
}
