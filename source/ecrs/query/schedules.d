/// Schedules and memoized incremental ECS systems over `ecrs.query`: `demanding`, `whenChangedAt`, `Memo`, `runSystem`, and `System`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// static import ecrs.schedules;
/// struct Doubling {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return 2 * key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable int[3] keys = [1, 2, 3];
/// assert(ecrs.schedules.sequential(engine, demanding!Doubling(keys[]), whenChangedAt(demanding!Doubling(keys[0 .. 1]), null)));
/// ---
module ecrs.query.schedules;

static import ecrs.context;
static import ecrs.query.components;
static import ecrs.query.execution;
static import ecrs.query.runtime;
static import ecrs.query.types;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import ecrs.storage;
static import fp.dynarray;
static import fp.lifecycle;
static import std.algorithm.sorting;


@nogc nothrow:


// --- demanding batches as schedules ------------------------------------------

/// Copyable schedule wrapper running `ecrs.query.demandEach!Q(engine, keys)`.
/// `keys` must outlive the struct.
///
/// Params:
///   Q = Query type.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// struct Squaring {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key * key; }
/// }
/// immutable int[2] keys = [3, 4];
/// Demanding!Squaring batch = demanding!Squaring(keys[]);
/// auto copy = batch;
/// ---
struct Demanding(Q) if (isAnyQuery!Q) {
	const(Q.Key)[] keys; /// Keys demanded when invoked.

	@nogc nothrow:
	/// Demands `keys` on `engine`.
	///
	/// Params:
	///   E = `QueryEngine` or offset-0 host wrapper type.
	///   engine = Target engine.
	///
	/// Returns: True unless an allocation was refused.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import ecrs.query.execution;
	/// static import ecrs.query.types;
	/// struct Squaring {
	/// 	alias Key = int;
	/// 	alias Value = int;
	/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key * key; }
	/// }
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = ecrs.query.types.create(store);
	/// scope(exit) ecrs.query.types.free(engine);
	/// immutable int[2] keys = [3, 4];
	/// assert(demanding!Squaring(keys[])(engine));
	/// assert(*ecrs.query.execution.query!Squaring(engine, 4) == 16);
	/// ---
	bool opCall(E)(ref E engine) if (ecrs.query.types.isQueryEngine!E && ecrs.query.types.isQuery!(Q, E)) {
		return ecrs.query.execution.demandEach!Q(engine, keys);
	}
}

/// Creates a `Demanding!Q` schedule step over `keys`.
///
/// Params:
///   Q = Query type.
///   keys = Keys to demand.
///
/// Returns: Copyable `Demanding!Q` schedule.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// static import ecrs.schedules;
/// struct Squared {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key * key; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable int[2] small = [1, 2];
/// immutable int[2] large = [30, 40];
/// assert(ecrs.schedules.sequential(engine, demanding!Squared(small[]), demanding!Squared(large[])));
/// ---
Demanding!Q demanding(Q)(const(Q.Key)[] keys) if (isAnyQuery!Q) {
	return Demanding!Q(keys);
}


// --- revision-gated schedules ------------------------------------------------

/// Runs `schedule` over `engine` only when `verified == 0` or some entity in `watched` changed after `verified` (refreshing watched query entities first for early cutoff).
/// Updates `verified` to `engine.revision` on skip or success; leaves `verified` unchanged if `schedule` returns false.
///
/// Params:
///   S = Schedule type.
///   E = `QueryEngine` or offset-0 host wrapper type.
///   engine = Target engine.
///   schedule = Schedule to execute conditionally.
///   verified = Revision at which `schedule` was last confirmed current (`0` forces execution).
///   watched = Entities whose `ChangedAt` revisions gate execution.
///
/// Returns: True on skip or schedule success, false on schedule failure.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.runtime;
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// static size_t runs;
/// static bool count(ref ecrs.query.types.QueryEngine) @nogc nothrow { ++runs; return true; }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable target = ecrs.context.addEntity(store);
/// immutable ecrs.registry.EntityId[1] watched = [target];
/// ecrs.query.types.Revision verified = 0;
/// assert(whenChangedAt(engine, &count, verified, watched[]));
/// assert(whenChangedAt(engine, &count, verified, watched[]));
/// assert(runs == 1);
/// ecrs.query.runtime.beginRevision(engine);
/// assert(ecrs.query.runtime.markChanged(engine, target));
/// assert(whenChangedAt(engine, &count, verified, watched[]));
/// assert(runs == 2);
/// ---
bool whenChangedAt(S, E)(ref E engine, auto ref S schedule, ref ecrs.query.types.Revision verified, const(ecrs.registry.EntityId)[] watched) if (isEngineSchedule!(S, E)) {
	auto base = &ecrs.query.types.baseEngine(engine);
	assert(ecrs.query.runtime.runsNoQuery(*base), "cannot run whenChangedAt inside a query");
	assert(verified <= base.revision, "verified revision does not exceed engine revision");
	if (verified == base.revision) return true;
	if (verified != 0 && !changedSince(*base, verified, watched)) {
		verified = base.revision;
		return true;
	}
	if (!ecrs.schedules.sequential(engine, schedule)) return false;
	verified = base.revision;
	return true;
}

/// Copyable schedule wrapper binding `whenChangedAt` with its own `verified` revision.
/// `watched` must outlive the struct.
///
/// Params:
///   S = Inner schedule type.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// static bool succeeds(ref ecrs.query.types.QueryEngine) @nogc nothrow { return true; }
/// WhenChangedAt!(typeof(&succeeds)) step = whenChangedAt(&succeeds, null);
/// auto copy = step;
/// ---
struct WhenChangedAt(S) {
	S schedule; /// Inner schedule executed when watched entities change.
	const(ecrs.registry.EntityId)[] watched; /// Watched entity ids.
	ecrs.query.types.Revision verified = 0; /// Last confirmed revision.

	@nogc nothrow:
	/// Runs `schedule` over `engine` if any watched entity changed since `verified`.
	///
	/// Params:
	///   E = `QueryEngine` or offset-0 host wrapper type.
	///   engine = Target engine.
	///
	/// Returns: True on skip or success.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import ecrs.query.types;
	/// static bool succeeds(ref ecrs.query.types.QueryEngine) @nogc nothrow { return true; }
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = ecrs.query.types.create(store);
	/// scope(exit) ecrs.query.types.free(engine);
	/// auto step = whenChangedAt(&succeeds, null);
	/// assert(step(engine));
	/// assert(step(engine));
	/// ---
	bool opCall(E)(ref E engine) if (isEngineSchedule!(S, E)) {
		return .whenChangedAt(engine, schedule, verified, watched);
	}
}

/// Creates a bound `WhenChangedAt!S` schedule step.
///
/// Params:
///   S = Inner schedule type.
///   schedule = Schedule to run conditionally.
///   watched = Watched entity ids.
///
/// Returns: Copyable `WhenChangedAt!S` schedule.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// static import ecrs.schedules;
/// static bool succeeds(ref ecrs.query.types.QueryEngine) @nogc nothrow { return true; }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable target = ecrs.context.addEntity(store);
/// immutable ecrs.registry.EntityId[1] watched = [target];
/// auto step = ecrs.schedules.sequential(whenChangedAt(&succeeds, watched[]), &succeeds);
/// assert(step(engine));
/// ---
WhenChangedAt!S whenChangedAt(S)(S schedule, const(ecrs.registry.EntityId)[] watched) {
	return WhenChangedAt!S(schedule, watched);
}


// --- memoized incremental ECS systems ----------------------------------------

/// True if `S` conforms to the incremental system protocol for engine `E`: declares component `S.Tag` and `static bool run(ref E, EntityId) @nogc nothrow` (plus optional `Order`, `orderOf`, and `compare` hooks).
///
/// Params:
///   S = Candidate system struct.
///   E = `QueryEngine` or offset-0 host wrapper type.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// struct Seen {
/// 	alias Tag = int;
/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
/// }
/// static assert(isSystem!Seen);
/// static assert(!isSystem!int);
/// ---
enum isSystem(S, E = ecrs.query.types.QueryEngine) = ecrs.query.types.isQueryEngine!E && is(S.Tag) && __traits(compiles, (ref E engine, ecrs.registry.EntityId entity) @nogc nothrow {
	bool passed = S.run(engine, entity);
});

/// Per-entity memoized query backing incremental system `S`: caches `S.run(engine, entity)` and queues stale entities via `onStale` for incremental re-runs.
///
/// Params:
///   S = System struct.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// struct Memoed {
/// 	alias Tag = int;
/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
/// }
/// static assert(ecrs.query.types.isQuery!(Memo!Memoed));
/// ---
struct Memo(S) if (isAnySystem!S) {
	alias Key = ecrs.relation.Relation!1; /// Entity in `S.Tag`'s domain.
	alias Value = bool; /// Result returned by `S.run`.

	/// Records a read of the entity and invokes `S.run`.
	///
	/// Params:
	///   E = `QueryEngine` or offset-0 host wrapper type.
	///   engine = Target engine.
	///   key = Single-entity relation key.
	///
	/// Returns: Result of `S.run`.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import ecrs.query.execution;
	/// static import ecrs.query.types;
	/// static import ecrs.registry;
	/// struct Nonzero {
	/// 	alias Tag = int;
	/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return entity != ecrs.registry.invalidEntity; }
	/// }
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = ecrs.query.types.create(store);
	/// scope(exit) ecrs.query.types.free(engine);
	/// immutable entity = ecrs.context.addEntity(store);
	/// assert(*ecrs.query.execution.query!(Memo!Nonzero)(engine, Memo!Nonzero.Key([entity])));
	/// ---
	static bool compute(E)(ref E engine, Key key) @nogc nothrow if (isSystem!(S, E)) {
		return ecrs.query.runtime.read(ecrs.query.types.baseEngine(engine), key.related[0]) && S.run(engine, key.related[0]);
	}

	/// Queues the entity in `SystemState!S` when its memo goes stale; on refusal forces a full domain scan next run.
	///
	/// Params:
	///   E = `QueryEngine` or offset-0 host wrapper type.
	///   engine = Target engine.
	///   key = Stale entity key.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import ecrs.query.types;
	/// static import ecrs.registry;
	/// struct Queued {
	/// 	alias Tag = int;
	/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
	/// }
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = ecrs.query.types.create(store);
	/// scope(exit) ecrs.query.types.free(engine);
	/// Memo!Queued.onStale(engine, Memo!Queued.Key([1]));
	/// ---
	static void onStale(E)(ref E engine, Key key) @nogc nothrow if (ecrs.query.types.isQueryEngine!E) {
		auto state = ecrs.context.findSingletonForWriting!(ecrs.query.components.SystemState!S)(*ecrs.query.types.baseEngine(engine).store);
		if (state !is null && !fp.dynarray.pushBack(state.related, key.related[0]))
			state.lastRunRevision = 0;
	}
}

/// Runs incremental system `S` over its `S.Tag` domain via `demandEach!(Memo!S)`: scans all `S.Tag` entities on first run (or after edge/log loss), and thereafter visits only stale memos, newly changed entities, and reporting memos.
/// Evicts memos for entities that lost `S.Tag`.
/// Must be called while no thread is demanding.
///
/// Params:
///   S = System struct conforming to `isSystem!(S, E)`.
///   E = `QueryEngine` or offset-0 host wrapper type.
///   engine = Target engine.
///
/// Returns: True on success, false on allocation refusal (forcing a full scan on the next run).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.execution;
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// struct Positive {
/// 	alias Tag = int;
/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow {
/// 		return ecrs.context.getComponent!int(*engine.store, entity) > 0;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// assert(runSystem!Positive(engine));
/// assert(*ecrs.query.execution.query!(Memo!Positive)(engine, Memo!Positive.Key([entity])));
/// ---
bool runSystem(S, E)(ref E engine) @trusted if (isSystem!(S, E)) {
	alias QueryType = Memo!S;
	auto base = &ecrs.query.types.baseEngine(engine);
	cast(void) ecrs.query.execution.revalidateStale(*base);
	auto state = ecrs.context.findSingletonForWriting!(ecrs.query.components.SystemState!S)(*base.store);
	if (state is null) state = ecrs.context.addSingleton!(ecrs.query.components.SystemState!S)(*base.store);
	if (state is null) {
		base.refused = true;
		return false;
	}
	assert(state.lastRunRevision <= base.revision, "system revision does not exceed engine revision");
	auto changes = ecrs.query.runtime.changesSince(*base, state.cursor);
	immutable whole = state.lastRunRevision == 0 || !changes.complete || base.edgesMissing;
	auto queued = state.related;
	state.related = fp.dynarray.DynamicArray!(ecrs.registry.EntityId).init;
	scope(exit) fp.dynarray.free(queued);
	fp.dynarray.DynamicArray!(Visit!S) visits;
	fp.dynarray.DynamicArray!(QueryType.Key) keys;
	scope(exit) {
		fp.dynarray.free(visits);
		fp.dynarray.free(keys);
	}
	bool gathered;
	if (whole) {
		auto storage = ecrs.context.getStorage(*cast(const(ecrs.context.Context)*) base.store, ecrs.registry.componentId!(S.Tag)());
		gathered = gatherVisits!(S, E)(engine, storage is null ? null : ecrs.storage.slotOwnersOf(*storage), visits);
	} else {
		gathered = gatherVisits!(S, E)(engine, fp.dynarray.slice(queued), visits)
			&& gatherVisits!(S, E)(engine, changes.entities, visits);
	}
	if (gathered && fp.dynarray.size(visits) && !fp.dynarray.reserve(keys, fp.dynarray.size(visits))) gathered = false;
	foreach (ref item; fp.dynarray.slice(visits)) {
		if (!gathered) break;
		cast(void) fp.dynarray.pushBack(keys, QueryType.Key([item.entity]));
	}
	bool ran = gathered && ecrs.query.execution.demandEach!QueryType(engine, fp.dynarray.slice(keys));
	state = ecrs.context.findSingletonForWriting!(ecrs.query.components.SystemState!S)(*base.store);
	if (ran) {
		foreach (ref key; fp.dynarray.slice(keys)) {
			immutable queryEntity = ecrs.query.execution.find!QueryType(*base, key);
			if (queryEntity == ecrs.registry.invalidEntity) continue;
			immutable hasOwn = ecrs.query.runtime.hasOwnReports(*base, queryEntity);
			immutable hasBelow = ecrs.context.getComponent!(ecrs.query.components.Verification)(*base.store, queryEntity).reports;
			if (!hasOwn && !hasBelow) continue;
			if (!fp.dynarray.pushBack(state.related, key.related[0])) {
				ran = false;
				break;
			}
		}
	}
	if (!ran) {
		state.lastRunRevision = 0;
		base.refused = true;
		return false;
	}
	assert(changes.next >= state.cursor || !changes.complete, "change cursor did not move backwards");
	state.lastRunRevision = base.revision;
	state.cursor = changes.next;
	return true;
}

/// Copyable schedule step invoking `runSystem!S`.
///
/// Params:
///   S = System struct.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// struct Swept {
/// 	alias Tag = int;
/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
/// }
/// System!Swept step;
/// auto copy = step;
/// ---
struct System(S) if (isAnySystem!S) {
	@nogc nothrow:
	/// Runs `S` over `engine`.
	///
	/// Params:
	///   E = `QueryEngine` or offset-0 host wrapper type.
	///   engine = Target engine.
	///
	/// Returns: True on success, false on refusal.
	///
	/// Examples:
	/// ---
	/// static import ecrs.context;
	/// static import ecrs.query.types;
	/// static import ecrs.registry;
	/// struct Swept {
	/// 	alias Tag = int;
	/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
	/// }
	/// auto store = ecrs.context.create();
	/// scope(exit) ecrs.context.free(store);
	/// auto engine = ecrs.query.types.create(store);
	/// scope(exit) ecrs.query.types.free(engine);
	/// assert(System!Swept()(engine));
	/// ---
	bool opCall(E)(ref E engine) if (isSystem!(S, E)) {
		return runSystem!S(engine);
	}
}


// --- helpers -----------------------------------------------------------------

private enum isAnyQuery(Q) = is(Q.Key) && is(Q.Value) && fp.lifecycle.isBitMoveable!(Q.Key) && __traits(hasMember, Q, "compute");

private enum isAnySystem(S) = is(S.Tag) && __traits(hasMember, S, "run");

private enum isEngineSchedule(S, E) = ecrs.query.types.isQueryEngine!E && __traits(compiles, (ref S schedule, ref E engine) {
	bool ran = ecrs.schedules.sequential(engine, schedule);
});

private bool changedSince(ref ecrs.query.types.QueryEngine engine, ecrs.query.types.Revision since, const(ecrs.registry.EntityId)[] watched) {
	ecrs.query.execution.beginReading(engine);
	scope(exit) ecrs.query.execution.endReading(engine);
	foreach (entity; watched) {
		if (auto info = ecrs.context.findComponent!(ecrs.query.components.Hooks)(*engine.store, entity))
			if (!info.bringUpToDate(engine, entity)) return true;
		if (ecrs.query.runtime.changedAt(engine, entity) > since) return true;
	}
	return false;
}

private struct Visit(S) {
	ecrs.registry.EntityId entity;
	static if (is(S.Order)) S.Order order;
}

private bool visitsBefore(S, E)(ref E engine, ref const Visit!S first, ref const Visit!S second) {
	static if (is(S.Order)) {
		immutable ordering = S.compare(engine, first.order, second.order);
		if (ordering != 0) return ordering < 0;
	}
	return first.entity < second.entity;
}

private bool gatherVisits(S, E)(ref E engine, const(ecrs.registry.EntityId)[] candidates, ref fp.dynarray.DynamicArray!(Visit!S) output) @trusted {
	auto base = &ecrs.query.types.baseEngine(engine);
	foreach (entity; candidates) {
		if (entity == ecrs.registry.invalidEntity) continue;
		if (!ecrs.context.hasComponent!(S.Tag)(*base.store, entity)) {
			ecrs.query.execution.evict!(Memo!S)(engine, Memo!S.Key([entity]));
			continue;
		}
		Visit!S item = Visit!S(entity);
		static if (is(S.Order)) item.order = S.orderOf(engine, entity);
		if (!fp.dynarray.pushBack(output, item)) return false;
	}
	auto items = fp.dynarray.slice(output);
	std.algorithm.sorting.sort!((ref first, ref second) => visitsBefore!(S, E)(engine, first, second))(items);
	size_t kept = 0;
	foreach (i, ref item; items)
		if (i == 0 || item.entity != items[kept - 1].entity) items[kept++] = item;
	if (kept < items.length) cast(void) fp.dynarray.removeLast(output, items.length - kept);
	foreach (i; 1 .. kept) {
		assert(items[i - 1].entity != items[i].entity, "deduplicated visits contain no duplicates");
		assert(!visitsBefore!(S, E)(engine, items[i], items[i - 1]), "visits remain sorted");
	}
	return true;
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Smoke test of demanding, whenChangedAt, and runSystem on QueryEngine.
	static struct Mark { int value; }
	static shared size_t visitCount;
	static struct CheckMark {
		alias Tag = Mark;
		static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow {
			static import core.atomic;
			core.atomic.atomicOp!"+="(visitCount, 1);
			return ecrs.context.getComponent!Mark(*engine.store, entity).value > 0;
		}
	}
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = ecrs.query.types.create(store);
	scope(exit) ecrs.query.types.free(engine);
	immutable first = ecrs.context.addEntity(store);
	ecrs.context.addComponent!Mark(store, first).value = 1;
	assert(runSystem!CheckMark(engine), "first runSystem succeeds");
	assert(visitCount == 1, "first run visited entity");
	ecrs.query.runtime.beginRevision(engine);
	assert(System!CheckMark()(engine), "second runSystem skips unchanged entity");
	assert(visitCount == 1, "unchanged entity was not re-run");
	ecrs.query.runtime.beginRevision(engine);
	ecrs.context.getForWriting!Mark(store, first).value = 2;
	assert(ecrs.query.runtime.markChanged(engine, first), "markChanged succeeds");
	assert(runSystem!CheckMark(engine), "runSystem re-runs changed entity");
	assert(visitCount == 2, "changed entity re-ran once");
}
