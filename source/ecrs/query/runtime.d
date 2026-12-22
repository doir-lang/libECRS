/// Active-query reads, owned outputs, entity creation, revision updates, change tracking, report hook helpers, and safe renumbering/compaction for `ecrs.query`.
module ecrs.query.runtime;

static import bc.monitor;
static import bc.platform;
static import bc.spinlock;
static import bc.spinlock.striped;
static import bc.thread;
static import core.atomic;
static import ecrs.context;
static import ecrs.query.components;
static import ecrs.query.execution;
import ecrs.query.types : attached, beginExclusive, deferringReports, endExclusive, local, maxThreads, notRunning, QueryEngine, Revision, safepoint;
static import ecrs.registry;
static import ecrs.storage;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;


@nogc nothrow:


// --- active query tracking and failure ---------------------------------------

/// Whether the calling thread is currently running no query on `engine`.
///
/// Params:
///   engine = Query engine to check.
///
/// Returns: True when no query frame is active on this thread for `engine`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(runsNoQuery(engine));
/// ---
bool runsNoQuery(ref QueryEngine engine) {
	return !attached(engine) || fp.dynarray.size(local.stack) == 0;
}

/// Reports an allocation refusal encountered by the running query outside engine calls, failing every frame on the calling thread's stack and setting `engine.refused`.
/// The calling `compute` should return promptly; its returned value is discarded.
///
/// Params:
///   engine = Active query engine.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// struct FailOnCompute {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.QueryEngine engine, int key) @nogc nothrow {
/// 		fail(engine);
/// 		return key;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// assert(ecrs.query.query!FailOnCompute(engine, 1) is null);
/// assert(engine.refused);
/// ---
void fail(ref QueryEngine engine) {
	// A null returned from breaking a cross-thread wait cycle is not an allocation refusal.
	if (!attached(engine) || !local.abandoned) core.atomic.atomicStore(bc.platform.asShared(engine.refused), true);
	if (attached(engine)) {
		foreach (ref frame; fp.dynarray.slice(local.stack)) frame.refused = true;
	}
}

/// Innermost running query entity on the calling thread, or `ecrs.registry.invalidEntity` outside any query.
///
/// Params:
///   engine = Active query engine.
///
/// Returns: Running query `EntityId`, or `ecrs.registry.invalidEntity`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(currentQuery(engine) == ecrs.registry.invalidEntity);
/// ---
ecrs.registry.EntityId currentQuery(ref QueryEngine engine) {
	assert(runsNoQuery(engine) || local.holding, "running query holds shared section of engine");
	immutable queryEntity = runsNoQuery(engine) ? ecrs.registry.invalidEntity : fp.dynarray.back(local.stack).query;
	assert(runsNoQuery(engine) || queryEntity != ecrs.registry.invalidEntity, "active query frame names a valid query entity");
	return queryEntity;
}


// --- dependency reads and push staleness -------------------------------------

/// Records that the running query read `entity` so future changes to `entity` invalidate it.
/// Reads outside any query are ignored and return true.
/// If `entity` is provisional on a running cycle head, propagates provisionality (waiting if owned by another thread).
/// Returns false on allocation refusal (calling `fail`) or when abandoning to break a cross-thread wait cycle.
///
/// Params:
///   engine = Active query engine.
///   entity = Entity read by the active query.
///
/// Returns: True on success, or false on refusal/abandonment.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// static import ecrs.relation;
/// struct ReadRev {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		immutable target = key.related[0];
/// 		if (!read(engine, target)) return 0;
/// 		return cast(int) changedAt(engine, target);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// immutable target = ecrs.context.addEntity(store);
/// assert(markChanged(engine, target));
/// assert(*ecrs.query.query!ReadRev(engine, ReadRev.Key([target])) == 1);
/// beginRevision(engine);
/// assert(markChanged(engine, target));
/// assert(*ecrs.query.query!ReadRev(engine, ReadRev.Key([target])) == 2);
/// ---
bool read(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	if (!engine.trackDependencies && core.atomic.atomicLoad(bc.platform.asShared(engine.provisionalCount)) == 0)
		return true;
	if (runsNoQuery(engine)) return true;
	auto stack = local.stack;
	immutable count = fp.dynarray.size(stack);
	assert(count > 0, "active stack is non-empty");
	assert(count <= engine.depthLimit + 1, "active stack stays within depth limit");
	auto top = &stack[count - 1];
	if (top.query == entity) return true;
	assert(entity != ecrs.registry.invalidEntity, "cannot record read of invalidEntity");
	for (;;) {
		auto provisional = ecrs.context.findComponent!(ecrs.query.components.ProvisionalOn)(*engine.store, entity);
		if (provisional is null) break;
		immutable headFrame = frameOf(engine, provisional.head);
		if (headFrame == notRunning) {
			if (!waitForRunner(engine, provisional.head)) return false;
			continue;
		}
		if (deferringReports) {
			abandon(engine);
			return false;
		}
		top.cycle = true;
		if (headFrame < count - 1 && headFrame < top.head) top.head = headFrame;
		break;
	}
	if (!engine.trackDependencies) return true;
	auto dependencies = &ecrs.context.getForWriting!(ecrs.query.components.Reads)(*engine.store, top.query);
	auto recorded = fp.dynarray.slice(dependencies.related);
	foreach (prior; recorded[recorded.length > recentReads ? recorded.length - recentReads : 0 .. $])
		if (prior == entity) return true;
	if (fp.dynarray.pushBack(dependencies.related, entity)) {
		assert(*fp.dynarray.back(dependencies.related) == entity, "recorded read matches entity");
		return true;
	}
	fail(engine);
	return false;
}

/// Marks every query entity recorded in `entity`'s `ReadBy` list stale and queues it for `ecrs.query.revalidateStale`.
/// Call before removing an input entity whose id might later be reused; allocation refusal sets `engine.edgesMissing`.
///
/// Params:
///   engine = Target query engine.
///   entity = Entity whose readers should be marked stale.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// static import ecrs.relation;
/// struct Touch {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref ecrs.query.QueryEngine engine, Key key) @nogc nothrow { return read(engine, key.related[0]); }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// immutable target = ecrs.context.addEntity(store);
/// assert(*ecrs.query.query!Touch(engine, Touch.Key([target])));
/// markReadersStale(engine, target);
/// assert(*ecrs.query.query!Touch(engine, Touch.Key([target])));
/// ---
void markReadersStale(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "cannot mark readers of invalidEntity stale");
	if (!engine.trackDependencies) return;
	auto lock = &bc.spinlock.striped.stripeFor(engine.entityLocks, entity);
	bc.spinlock.lockForReading(*lock);
	scope(exit) bc.spinlock.unlockForReading(*lock);
	auto dependents = ecrs.context.findComponent!(ecrs.query.components.ReadBy)(*engine.store, entity);
	if (dependents is null) return;
	foreach (queryEntity; fp.dynarray.slice(dependents.related)) {
		auto verified = ecrs.context.findComponent!(ecrs.query.components.Verification)(*engine.store, queryEntity);
		if (verified is null) continue;
		bool claimedStale = false;
		ulong current = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
		for (;;) {
			if ((current >> 1) == engine.revision || (current & 1) != 0) break;
			if (core.atomic.cas(&bc.platform.asShared(verified.state), current, current | 1)) {
				claimedStale = true;
				break;
			}
			current = core.atomic.atomicLoad(bc.platform.asShared(verified.state));
		}
		if (!claimedStale) continue;
		bool queued;
		{
			auto pending = bc.monitor.write(engine.staleQueue);
			queued = fp.dynarray.pushBack(pending.value, queryEntity);
			if (queued) core.atomic.atomicOp!"+="(bc.platform.asShared(engine.staleQueued), 1);
			assert(!queued || *fp.dynarray.back(pending.value) == queryEntity, "queued stale query matches");
		}
		if (!queued) core.atomic.atomicStore(bc.platform.asShared(engine.edgesMissing), true);
	}
}


// --- owned outputs and query-created entities --------------------------------

/// Whether a recorded query output owns the entire component or shares it with other queries.
enum OutputUniqueness : ubyte {
	shared_, /// Multiple queries append to the same component; duplicate `(entity, component)` records in one run are ignored.
	unique, /// One query exclusively owns the entire component.
}

/// Records that the running query wrote `item` so its re-run or eviction strips what it wrote and its early cutoff hashes what it wrote.
/// Use `produce` for whole components; use `recordOutput` with `OutputUniqueness.shared_` for shared log components.
/// Returns false on allocation refusal (calling `fail`).
///
/// Params:
///   engine = Active query engine.
///   item = Output descriptor pairing entity, component id, strip callback, and hash callback.
///   uniqueness = Whether the query owns the whole component or shares it.
///
/// Returns: True on success, false on allocation refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// static import ecrs.registry;
/// static import fp.dynarray;
/// static void stripEntry(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow {}
/// static size_t hashEntry(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow { return 0; }
/// struct RecordShared {
/// 	alias Key = int;
/// 	alias Value = size_t;
/// 	static size_t compute(ref ecrs.query.QueryEngine engine, int key) @nogc nothrow {
/// 		immutable item = ecrs.query.Output(ecrs.registry.componentId!int(), &stripEntry, &hashEntry, [currentQuery(engine)]);
/// 		if (!recordOutput(engine, item, OutputUniqueness.shared_) || !recordOutput(engine, item, OutputUniqueness.shared_)) return 0;
/// 		return fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.Outputs)(*engine.store, currentQuery(engine)).items);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// assert(*ecrs.query.query!RecordShared(engine, 1) == 1);
/// ---
bool recordOutput(ref QueryEngine engine, ecrs.query.components.Output item, OutputUniqueness uniqueness = OutputUniqueness.unique) {
	immutable queryEntity = currentQuery(engine);
	assert(queryEntity != ecrs.registry.invalidEntity, "cannot record output outside a query");
	assert(item.entity != ecrs.registry.invalidEntity, "output must target a valid entity");
	assert(item.strip !is null, "output requires a strip callback");
	assert(item.hash !is null, "output requires a hash callback");
	if (!engine.trackDependencies) return true;
	auto outputs = &ecrs.context.getForWriting!(ecrs.query.components.Outputs)(*engine.store, queryEntity);
	if (uniqueness == OutputUniqueness.shared_) {
		foreach (existing; fp.dynarray.slice(outputs.items))
			if (existing.entity == item.entity && existing.component == item.component) return true;
	}
	if (fp.dynarray.pushBack(outputs.items, item)) return true;
	fail(engine);
	return false;
}

/// Default `StripFunction` for whole-component outputs: removes `component` from `entity` if present.
///
/// Params:
///   store = ECRS context.
///   entity = Target entity.
///   component = Component id to strip.
///   owner = Owning query entity (unused for whole components).
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// removeOwnedComponent(store, entity, ecrs.registry.componentId!int(), ecrs.registry.invalidEntity);
/// assert(!ecrs.context.hasComponent!int(store, entity));
/// ---
void removeOwnedComponent(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) {
	cast(void) owner;
	assert(!ecrs.context.inTransaction(store), "cannot strip query output inside a transaction");
	if (ecrs.context.hasComponent(store, entity, component))
		cast(void) ecrs.context.removeComponent(store, entity, component);
	assert(!ecrs.context.hasComponent(store, entity, component), "stripped output component was removed");
}

/// Default `HashFunction` for whole-component outputs: hashes `C` via `C.contentHash` if declared, `fp.lifecycle.contentHash` otherwise, or `1`/`0` for tag components.
///
/// Params:
///   C = Component type.
///   store = ECRS context.
///   entity = Target entity.
///   component = Component id of `C`.
///   owner = Owning query entity (unused for whole components).
///
/// Returns: Content hash of `C` on `entity`, or `0` if absent.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable entity = ecrs.context.addEntity(store);
/// immutable id = ecrs.registry.componentId!int();
/// assert(hashComponent!int(store, entity, id, ecrs.registry.invalidEntity) == 0);
/// *ecrs.context.addComponent!int(store, entity) = 1;
/// assert(hashComponent!int(store, entity, id, ecrs.registry.invalidEntity) != 0);
/// ---
size_t hashComponent(C)(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @trusted {
	cast(void) owner;
	static if (ecrs.storage.isTag!C) return ecrs.context.hasComponent(store, entity, component) ? 1 : 0;
	else {
		auto slot = cast(const(C)*) ecrs.context.findComponent(store, entity, component, C.sizeof);
		if (slot is null) return 0;
		static if (__traits(hasMember, C, "contentHash")) return C.contentHash(*slot);
		else return fp.lifecycle.contentHash(*slot);
	}
}

/// Adds component `C` to `entity` owned by the running query so re-runs and evictions strip it and early cutoff hashes its contents.
/// `entity` must not already carry `C`; returns null on allocation refusal (calling `fail`).
///
/// Params:
///   C = Component type to attach.
///   engine = Active query engine.
///   entity = Target entity.
///
/// Returns: Writable pointer to the added `C`, or null on refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// static import ecrs.relation;
/// struct Width { int value; }
/// struct Measure {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = bool;
/// 	static bool compute(ref ecrs.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		auto width = produce!Width(engine, key.related[0]);
/// 		if (width is null) return false;
/// 		width.value = 4;
/// 		return true;
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// immutable target = ecrs.context.addEntity(store);
/// assert(*ecrs.query.query!Measure(engine, Measure.Key([target])));
/// assert(ecrs.context.getComponent!Width(store, target).value == 4);
/// ---
C* produce(C)(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(entity != ecrs.registry.invalidEntity, "cannot produce component on invalidEntity");
	immutable id = ecrs.registry.componentId!C();
	assert(id != fp.pointer.notFound, "component id registration succeeded");
	if (!recordOutput(engine, ecrs.query.components.Output(id, &removeOwnedComponent, &hashComponent!C, [entity]), OutputUniqueness.unique))
		return null;
	beginExclusive(engine);
	auto component = ecrs.context.addComponent!C(*engine.store, entity);
	endExclusive(engine);
	if (component is null) fail(engine);
	return component;
}

/// Creates or deterministically reuses the n-th entity owned by the running query, attaching `Provenance(origin)`.
/// Re-runs reuse the same entity ids in sequence order so memoized values containing created ids stay equal for early cutoff.
/// Returns `ecrs.registry.invalidEntity` on allocation refusal (calling `fail`).
///
/// Params:
///   engine = Active query engine.
///   origin = Source entity recorded in `Provenance`.
///
/// Returns: Owned entity id, or `ecrs.registry.invalidEntity` on refusal.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query;
/// static import ecrs.relation;
/// struct Derive {
/// 	alias Key = ecrs.relation.Relation!1;
/// 	alias Value = ecrs.relation.Relation!1;
/// 	static Value compute(ref ecrs.query.QueryEngine engine, Key key) @nogc nothrow {
/// 		return Value([createEntity(engine, key.related[0])]);
/// 	}
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.create(store);
/// scope(exit) ecrs.query.free(engine);
/// immutable source = ecrs.context.addEntity(store);
/// immutable made = ecrs.query.query!Derive(engine, Derive.Key([source])).related[0];
/// assert(ecrs.context.getComponent!(ecrs.query.Provenance)(store, made).origin == source);
/// ---
ecrs.registry.EntityId createEntity(ref QueryEngine engine, ecrs.registry.EntityId origin) {
	immutable entity = nextCreated(engine);
	if (entity == ecrs.registry.invalidEntity) return ecrs.registry.invalidEntity;
	auto provenance = produce!(ecrs.query.components.Provenance)(engine, entity);
	if (provenance is null) return ecrs.registry.invalidEntity;
	provenance.origin = origin;
	assert(ecrs.context.getComponent!(ecrs.query.components.Provenance)(*engine.store, entity).origin == origin, "created entity records its provenance origin");
	return entity;
}


// --- report hook queries -----------------------------------------------------

/// Returns whether `queryEntity` directly holds host-recorded reports according to `engine.reportHooks`.
///
/// Params:
///   engine = Target query engine.
///   queryEntity = Query entity to inspect.
///
/// Returns: True when `reportHooks.hasOwn` is set and returns true.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(!hasOwnReports(engine, 1));
/// ---
bool hasOwnReports(ref const QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	if (engine.reportHooks is null || engine.reportHooks.hasOwn is null) return false;
	return engine.reportHooks.hasOwn(*engine.store, queryEntity);
}


// --- revisions, input changes, and safe renumbering --------------------------

/// Advances `engine.revision` for a new batch of input edits; must be called while no thread is demanding.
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
/// beginRevision(engine);
/// assert(engine.revision == 2);
/// ---
void beginRevision(ref QueryEngine engine) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "cannot begin revision while threads demand");
	immutable before = engine.revision;
	++engine.revision;
	assert(engine.revision > before, "revision counter did not wrap");
	immutable logged = fp.dynarray.size(bc.monitor.read(engine.changes).value.entries);
	if (logged > ecrs.context.entityCount(*engine.store)) dropChanges(engine, false);
	assert(fp.dynarray.size(bc.monitor.read(engine.changes).value.entries) <= ecrs.context.entityCount(*engine.store), "change log stays bounded by entity count");
}

/// Records that input `entity` changed in `engine.revision`, marks its dependents stale via `markReadersStale`, and appends `entity` to the change log.
/// Must be called while no thread is demanding; returns false on allocation refusal.
///
/// Params:
///   engine = Target query engine.
///   entity = Changed or newly created input entity.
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
/// immutable entity = ecrs.context.addEntity(store);
/// assert(markChanged(engine, entity));
/// assert(changedAt(engine, entity) == engine.revision);
/// ---
bool markChanged(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "cannot mark input changed while threads demand");
	assert(entity != ecrs.registry.invalidEntity, "cannot mark invalidEntity changed");
	if (!ecrs.context.setComponent!(ecrs.query.components.ChangedAt)(*engine.store, entity, ecrs.query.components.ChangedAt(engine.revision)))
		return false;
	assert(changedAt(engine, entity) == engine.revision, "ChangedAt updated to current revision");
	markReadersStale(engine, entity);
	immutable logged = fp.dynarray.pushBack(bc.monitor.write(engine.changes).value.entries, entity);
	if (!logged) dropChanges(engine, true);
	return true;
}

/// Slice of entities returned by `changesSince` alongside the cursor for the next read.
struct Changes {
	const(ecrs.registry.EntityId)[] entities; /// Entities recorded oldest-first; valid until the next `markChanged`, `beginRevision`, or renumbering.
	size_t next; /// Cursor past the returned entries for the next `changesSince` call.
	bool complete; /// False if older entries were dropped before `cursor`, requiring a full domain scan.
}

/// Returns the entities recorded by `markChanged` since `cursor`, or `complete == false` if the change log truncated entries before `cursor`.
///
/// Params:
///   engine = Target query engine.
///   cursor = Previous `Changes.next` cursor, or `0`.
///
/// Returns: `Changes` describing the delta slice and updated cursor.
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
/// immutable start = changesSince(engine, 0).next;
/// assert(markChanged(engine, entity));
/// auto delta = changesSince(engine, start);
/// assert(delta.complete);
/// assert(delta.entities == [entity]);
/// assert(changesSince(engine, delta.next).entities.length == 0);
/// ---
Changes changesSince(ref QueryEngine engine, size_t cursor) {
	auto log = bc.monitor.read(engine.changes);
	auto entries = fp.dynarray.slice(log.value.entries);
	immutable base = log.value.base;
	immutable end = base + entries.length;
	assert(end >= base, "change log end did not wrap");
	if (cursor < base || cursor > end) return Changes(null, end, false);
	auto delta = Changes(entries[cursor - base .. $], end, true);
	assert(delta.entities.length == end - cursor, "delta slice matches cursor range");
	return delta;
}

/// Returns the revision in which `entity` last changed, or `0` if never recorded.
///
/// Params:
///   engine = Target query engine.
///   entity = Entity to query.
///
/// Returns: Last `Revision` recorded in `ChangedAt`, or `0`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.query.types;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = ecrs.query.types.create(store);
/// scope(exit) ecrs.query.types.free(engine);
/// assert(changedAt(engine, ecrs.context.addEntity(store)) == 0);
/// ---
Revision changedAt(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	auto changed = ecrs.context.findComponent!(ecrs.query.components.ChangedAt)(*engine.store, entity);
	return changed is null ? 0 : changed.revision;
}

/// Safely renumbers all entities in `engine.store` via `ecrs.context.reorderEntities` after settling `staleQueue` and clearing the change log so no stale entity id survives across renumbering.
/// Must be called while no thread is demanding.
///
/// Params:
///   engine = Target query engine.
///   order = Permutation array passed to `ecrs.context.reorderEntities`.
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
/// immutable first = ecrs.context.addEntity(store);
/// immutable second = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, first) = 7;
/// immutable size_t[3] order = [0, 2, 1];
/// assert(renumber(engine, order[]));
/// assert(ecrs.context.getComponent!int(store, second) == 7);
/// ---
bool renumber(ref QueryEngine engine, const(size_t)[] order) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "cannot renumber while threads demand");
	cast(void) ecrs.query.execution.revalidateStale(engine);
	dropChanges(engine, false);
	assert(fp.dynarray.size(bc.monitor.read(engine.changes).value.entries) == 0, "change log cleared before renumber");
	return ecrs.context.reorderEntities(*engine.store, order);
}

/// Safely compacts live entities densely via `ecrs.context.compact` after settling `staleQueue` and clearing the change log.
/// Must be called while no thread is demanding.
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
/// immutable first = ecrs.context.addEntity(store);
/// immutable second = ecrs.context.addEntity(store);
/// *ecrs.context.addComponent!int(store, second) = 7;
/// assert(ecrs.context.removeEntity(store, first));
/// assert(compact(engine));
/// assert(ecrs.context.getComponent!int(store, first) == 7);
/// ---
bool compact(ref QueryEngine engine) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "cannot compact while threads demand");
	cast(void) ecrs.query.execution.revalidateStale(engine);
	dropChanges(engine, false);
	assert(fp.dynarray.size(bc.monitor.read(engine.changes).value.entries) == 0, "change log cleared before compact");
	return ecrs.context.compact(*engine.store);
}


// --- helpers -----------------------------------------------------------------

package(ecrs.query) enum size_t recentReads = 16;

package(ecrs.query) size_t frameOf(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(queryEntity != ecrs.registry.invalidEntity, "cannot query frame of invalidEntity");
	if (runsNoQuery(engine)) return notRunning;
	auto running = ecrs.context.findComponent!(ecrs.query.components.Claim)(*engine.store, queryEntity);
	if (running is null || core.atomic.atomicLoad(bc.platform.asShared(running.owner)) != local.self) return notRunning;
	assert(running.frame == notRunning || (running.frame < fp.dynarray.size(local.stack) && local.stack[running.frame].query == queryEntity), "claim frame matches running query on stack");
	return running.frame;
}

package(ecrs.query) void abandon(ref QueryEngine engine) {
	assert(attached(engine), "cannot abandon demand when not attached");
	assert(local.holding, "cannot abandon demand when not holding gate");
	local.abandoned = true;
	foreach (ref frame; fp.dynarray.slice(local.stack)) frame.refused = true;
}

package(ecrs.query) bool waitForRunner(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) {
	assert(local.self >= 1, "waiting owner id is at least 1");
	assert(local.self <= maxThreads, "waiting owner id stays within maxThreads");
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.waitingOn[local.self])) == ecrs.registry.invalidEntity, "thread waits on at most one query at a time");
	auto running = &ecrs.context.getComponent!(ecrs.query.components.Claim)(*engine.store, queryEntity);
	core.atomic.atomicStore(bc.platform.asShared(engine.waitingOn[local.self]), queryEntity);
	scope(exit) core.atomic.atomicStore(bc.platform.asShared(engine.waitingOn[local.self]), ecrs.registry.invalidEntity);
	for (;;) {
		uint owner = core.atomic.atomicLoad(bc.platform.asShared(running.owner));
		if (owner == 0) return true;
		uint highest = local.self;
		for (size_t hops = 0; owner != 0 && hops <= maxThreads; ++hops) {
			if (owner == local.self) {
				if (highest != local.self && !deferringReports) break;
				abandon(engine);
				return false;
			}
			if (owner > highest) highest = owner;
			immutable next = core.atomic.atomicLoad(bc.platform.asShared(engine.waitingOn[owner]));
			if (next == ecrs.registry.invalidEntity) break;
			owner = core.atomic.atomicLoad(bc.platform.asShared(ecrs.context.getComponent!(ecrs.query.components.Claim)(*engine.store, next).owner));
		}
		safepoint(engine);
		bc.thread.yield();
	}
}

package(ecrs.query) ulong packVerification(Revision revision) @nogc nothrow {
	return revision << 1;
}

package(ecrs.query) Revision verifiedRevision(ref const ecrs.query.components.Verification verified) @nogc nothrow {
	return core.atomic.atomicLoad(bc.platform.asShared(*cast(ulong*) &verified.state)) >> 1;
}

package(ecrs.query) ecrs.registry.EntityId nextCreated(ref QueryEngine engine) {
	assert(!runsNoQuery(engine), "cannot create owned entity outside a query");
	auto frame = fp.dynarray.back(local.stack);
	auto createdList = &ecrs.context.getForWriting!(ecrs.query.components.CreatedEntities)(*engine.store, frame.query);
	immutable sequence = frame.created++;
	assert(sequence <= fp.dynarray.size(createdList.related), "created entity sequence stays contiguous");
	if (sequence < fp.dynarray.size(createdList.related)) return createdList.related[sequence];
	beginExclusive(engine);
	immutable entity = ecrs.context.addEntity(*engine.store);
	endExclusive(engine);
	if (entity != ecrs.registry.invalidEntity && fp.dynarray.pushBack(createdList.related, entity)) {
		assert(fp.dynarray.size(createdList.related) == sequence + 1, "created entity stored at sequence slot");
		return entity;
	}
	if (entity != ecrs.registry.invalidEntity) {
		beginExclusive(engine);
		cast(void) ecrs.context.removeEntity(*engine.store, entity);
		endExclusive(engine);
	}
	fail(engine);
	return ecrs.registry.invalidEntity;
}

private void dropChanges(ref QueryEngine engine, bool lost) {
	auto log = bc.monitor.write(engine.changes);
	immutable base = log.value.base;
	log.value.base += fp.dynarray.size(log.value.entries) + lost;
	fp.dynarray.clear(log.value.entries);
	assert(log.value.base >= base, "change log base did not wrap");
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Revision progression, change log tracking, and truncation past store entity count.
	static import ecrs.query.types;
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = ecrs.query.types.create(store);
	scope(exit) ecrs.query.types.free(engine);
	assert(runsNoQuery(engine), "no query running initially");
	assert(currentQuery(engine) == ecrs.registry.invalidEntity, "no current query outside compute");
	immutable target = ecrs.context.addEntity(store);
	assert(changedAt(engine, target) == 0, "unmarked entity has revision 0");
	assert(markChanged(engine, target), "markChanged succeeds");
	assert(changedAt(engine, target) == 1, "markChanged records current revision");
	const delta = changesSince(engine, 0);
	assert(delta.complete, "change log is complete");
	assert(delta.entities == [target], "change log recorded target");
	beginRevision(engine);
	assert(engine.revision == 2, "beginRevision increments revision");
}
