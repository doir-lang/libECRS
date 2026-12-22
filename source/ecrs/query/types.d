/// Core types, host-wrapper traits, report-replay hooks, thread attachment, exclusive sections, and lifecycle for `ecrs.query`.
module ecrs.query.types;

static import bc.gate;
static import bc.monitor;
static import bc.platform;
static import bc.spinlock;
static import bc.spinlock.readerlock;
static import bc.spinlock.striped;
static import bc.threadpool;
static import core.atomic;
static import ecrs.context;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.hashtable;
static import fp.lifecycle;
static import fp.pointer;


@nogc nothrow:


// --- public types, traits, and hooks -----------------------------------------

/// Monotonic point in a `QueryEngine`'s history (`0` means "never recorded").
alias Revision = ulong;

/// Engine-detected failure category delivered to `ReportHooks.recordEngineError`.
enum EngineErrorKind : ubyte {
	cycle, /// A query demanded itself directly or transitively without a `cycleFallback`.
	runningEffect, /// A query read an effect owned by a query still running on the current stack.
	depthLimit, /// Nested demands or validations reached `QueryEngine.depthLimit`.
}

/// Callback attaching host report storage to a newly created spare query entity inside an exclusive section.
alias AttachReportFunction = bool function(ref ecrs.context.Context store, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Callback testing whether `queryEntity` directly holds recorded reports of its own.
alias HasReportFunction = bool function(ref const ecrs.context.Context store, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Callback clearing all reports stored directly on `queryEntity` before re-execution or eviction.
alias ClearReportFunction = void function(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Callback emitting all reports stored directly on `queryEntity` to the host sink in deterministic order.
alias EmitReportFunction = void function(ref QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Callback recording an engine-generated cycle or depth-limit error (`detail` holds the formatted query chain or failing query description).
alias RecordEngineErrorFunction = bool function(ref QueryEngine engine, EngineErrorKind kind, const(char)[] detail) @nogc nothrow;

/// Optional host callbacks connecting `ecrs.query`'s deterministic report-replay machinery (for compiler diagnostics or other side-effect accumulators) to host storage and sinks.
/// Leaving `QueryEngine.reportHooks` null disables report replay with zero overhead while preserving cycle and depth-limit failure semantics.
struct ReportHooks {
	AttachReportFunction attachOwn = null; /// Attaches host report storage to a spare query entity.
	HasReportFunction hasOwn = null; /// Reports whether a query entity directly holds reports.
	ClearReportFunction clearOwn = null; /// Clears reports stored directly on a query entity.
	EmitReportFunction emitOwn = null; /// Emits reports stored directly on a query entity.
	RecordEngineErrorFunction recordEngineError = null; /// Records a cycle, running-effect, or depth-limit error.
}

/// True if `E` is `QueryEngine` itself or a host wrapper struct embedding `QueryEngine` as its first field (`offsetof == 0`), allowing queries to accept `ref E` directly.
///
/// Params:
///   E = Candidate engine type.
///
/// Examples:
/// ---
/// struct CustomEngine {
/// 	QueryEngine base;
/// 	alias base this;
/// 	int extra;
/// }
/// static assert(isQueryEngine!QueryEngine);
/// static assert(isQueryEngine!CustomEngine);
/// static assert(!isQueryEngine!int);
/// ---
template isQueryEngine(E) {
	static if (is(E == QueryEngine))
		enum isQueryEngine = true;
	else static if (is(E == struct) && E.tupleof.length > 0 && is(typeof(E.tupleof[0]) == QueryEngine))
		enum isQueryEngine = E.tupleof[0].offsetof == 0;
	else
		enum isQueryEngine = false;
}

/// True if `Q` follows the query protocol for engine type `E`: bit-moveable `Q.Key`, `Q.Value`, and `static Q.Value compute(ref E, Q.Key) @nogc nothrow`.
///
/// Params:
///   Q = Candidate query struct.
///   E = Engine type accepted by `Q.compute` (defaults to `QueryEngine`).
///
/// Examples:
/// ---
/// struct AddOne {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key + 1; }
/// }
/// static assert(isQuery!AddOne);
/// static assert(!isQuery!int);
/// ---
enum isQuery(Q, E = QueryEngine) = isQueryEngine!E && is(Q.Key) && is(Q.Value) && fp.lifecycle.isBitMoveable!(Q.Key) && __traits(compiles, (ref E engine, Q.Key key) @nogc nothrow {
	Q.Value value = Q.compute(engine, key);
});

/// Returns the underlying `QueryEngine` of `engine` (either `engine` itself or its offset-0 embedded base).
///
/// Params:
///   E = Engine or host wrapper type.
///   engine = Engine instance.
///
/// Returns: Reference to the underlying `QueryEngine`.
///
/// Examples:
/// ---
/// struct Host {
/// 	QueryEngine base;
/// 	alias base this;
/// }
/// Host host;
/// assert(&baseEngine(host) is &host.base);
/// ---
ref QueryEngine baseEngine(E)(return ref E engine) @trusted if (isQueryEngine!E) {
	static if (is(E == QueryEngine)) return engine;
	else return engine.tupleof[0];
}

/// Recovers the enclosing host engine `E` from its offset-0 `QueryEngine` base.
///
/// Params:
///   E = Host engine type.
///   engine = Embedded `QueryEngine` at offset 0 of an `E`.
///
/// Returns: Reference to the enclosing `E`.
///
/// Examples:
/// ---
/// struct Host {
/// 	QueryEngine base;
/// 	alias base this;
/// 	int tag = 7;
/// }
/// Host host;
/// assert(hostEngine!Host(host.base).tag == 7);
/// ---
ref E hostEngine(E)(return ref QueryEngine engine) @trusted if (isQueryEngine!E) {
	static if (is(E == QueryEngine)) return engine;
	else {
		static assert(E.tupleof[0].offsetof == 0, "host wrapper must embed QueryEngine at offset 0");
		return *cast(E*) &engine;
	}
}

/// Default nested demand/validation depth limit (`4096` on native stacks, `48` on default 64 KiB WebAssembly stacks).
enum size_t defaultDepthLimit = platformDepthLimit;

/// Maximum number of threads that may demand concurrently on one `QueryEngine`.
enum size_t maxThreads = 256;

/// Number of striped locks partitioning concurrent per-entity lists (`ReadBy` and host shared-component logs).
enum size_t lockedShards = 64;

/// Bounded change log recorded by `ecrs.query.markChanged` so incremental systems learn which entities entered or changed in their domain.
///
/// Examples:
/// ---
/// ChangeLog log;
/// assert(log.entries.isNull);
/// assert(log.base == 0);
/// ---
struct ChangeLog {
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) entries; /// Entities marked changed, oldest first.
	size_t base; /// Count of entries dropped from the front over the engine's lifetime.
}

/// Demand-driven query engine over an `ecrs.context.Context`: tracks revisions, staleness, change log, concurrency gate, optional worker pool, and optional host report hooks.
/// Any thread may demand concurrently (`ecrs.query.query`); structural changes and revision boundaries (`beginRevision`, `markChanged`, `renumber`, `compact`) require no active demands.
struct QueryEngine {
	ecrs.context.Context* store; /// Backing ECRS store, which must outlive the engine.
	Revision revision = 1; /// Current revision number (always `>= 1`).
	size_t depthLimit = defaultDepthLimit; /// Maximum nested demand/validation depth before reporting a depth-limit error.
	/// Set atomically when an allocation is refused during a query or report emission; never cleared by the engine.
	bool refused = false;
	/// Optional worker pool for parallel `demandEach` and `buildDependents`; null runs work inline on the calling thread.
	bc.threadpool.ThreadPool* workers = null;
	/// Set while reverse dependency edges (`ReadBy`) are deferred or incomplete; cleared by `buildDependents`.
	bool edgesMissing = false;
	/// Records query `Reads`, `Outputs`, output hashes, and `ReadBy` edges when true; set false for single-revision batch runs with no edits or `beginRevision`.
	bool trackDependencies = true;
	/// Optional host report-replay hooks (null disables report storage and replay).
	const(ReportHooks)* reportHooks = null;
	alias context = store; /// Store alias recognized by `ecrs.schedules` so schedules run directly over `QueryEngine`.
	package(ecrs.query) bc.monitor.Monitor!(fp.dynarray.DynamicArray!(ecrs.registry.EntityId)) staleQueue; /// Stale query entities awaiting `revalidateStale`.
	package(ecrs.query) size_t staleQueued; /// Atomic queue length checked lock-free before settling.
	package(ecrs.query) size_t provisionalCount; /// Atomic count of active `ProvisionalOn` markers checked before skipping cycle propagation in batch mode.
	package(ecrs.query) bc.monitor.Monitor!ChangeLog changes; /// Change log appended by `markChanged`.
	package(ecrs.query) bool settling = false; /// True while `revalidateStale` runs and withholds reports.
	package(ecrs.query) size_t engineSerial; /// Unique serial distinguishing this engine from freed engines at the same address.
	package(ecrs.query) uint ownerIdsIssued; /// Atomic high-water mark of issued thread owner ids.
	package(ecrs.query) size_t[maxThreads] ownerThreads; /// Atomic owner-slot table mapping `ownerId - 1` to thread-local state address.
	package(ecrs.query) ecrs.registry.EntityId[maxThreads + 1] waitingOn; /// Atomic wait-graph edges for cross-thread deadlock cycle detection.
	package(ecrs.query) size_t demandingThreads; /// Atomic count of threads currently inside top-level demands or reading sections.
	package(ecrs.query) bc.gate.Gate gate; /// Shared/exclusive safepoint gate coordinating concurrent readers and structural writes.
	package(ecrs.query) bool demandsBlocked; /// Atomic flag blocking new demands while `revalidateStale` settles alone.
	package(ecrs.query) bc.spinlock.striped.Striped!(bc.spinlock.SpinLock, lockedShards) entityLocks; /// Striped locks guarding per-entity `ReadBy` and host shared-component logs.
}

/// Hash table index mapping `Q.Key` to its query entity for query type `Q`, stored as an ECRS singleton component.
/// Entity compaction rewrites entries in place and marks the table stale for lazy rehashing on the next lookup.
///
/// Params:
///   Q = Query type indexed by this table.
///
/// Examples:
/// ---
/// struct Square {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key * key; }
/// }
/// QueryTable!Square table;
/// table.finalize();
/// ---
struct QueryTable(Q) {
	/// Reader-writer monitor guarding the hash table and spare query entity pool.
	bc.monitor.Monitor!(TableState!Q, bc.spinlock.readerlock.ReaderLock) state;

	/// Remaps every stored query entity id and entity-bearing key in place and marks the table stale for lazy rehashing.
	///
	/// Params:
	///   self = Table component to remap.
	///   remap = Dense old-to-new entity mapping.
	///
	/// Examples:
	/// ---
	/// static import ecrs.registry;
	/// static import ecrs.relation;
	/// struct Echo {
	/// 	alias Key = ecrs.relation.Relation!1;
	/// 	alias Value = ecrs.relation.Relation!1;
	/// 	static Value compute(ref QueryEngine engine, Key key) @nogc nothrow { return key; }
	/// }
	/// QueryTable!Echo table;
	/// immutable ecrs.registry.EntityId[2] remap = [0, 1];
	/// QueryTable!Echo.remapEntities(table, remap[]);
	/// table.finalize();
	/// ---
	static void remapEntities(ref QueryTable self, const(ecrs.registry.EntityId)[] remap) @trusted @nogc nothrow {
		auto guard = bc.monitor.write(self.state);
		auto table = guard.value.table;
		foreach (stored; fp.hashtable.occupied(table)) {
			auto entry = table.ptr + (stored - table.ptr);
			TableEntry!Q.remapEntities(*entry, remap);
		}
		typeof(guard.value.spareQueries).remapEntities(guard.value.spareQueries, remap);
		guard.value.stale = true;
		assert(guard.value.table.isNull || fp.hashtable.validateInvariants(guard.value.table), "remapped query table satisfies hash table invariants");
	}

	/// Releases the hash table and spare query list when the component is removed.
	///
	/// Examples:
	/// ---
	/// struct Unit {
	/// 	alias Key = int;
	/// 	alias Value = int;
	/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return 0; }
	/// }
	/// QueryTable!Unit table;
	/// table.finalize();
	/// ---
	void finalize() @nogc nothrow {
		auto guard = bc.monitor.write(state);
		fp.hashtable.free(guard.value.table);
		guard.value.spareQueries.finalize();
		assert(guard.value.table.isNull, "query table freed");
		assert(guard.value.spareQueries.related.isNull, "spare query list freed");
	}
}


// --- exclusive section and striped entity locks ------------------------------

/// Enters `engine`'s exclusive section, pausing all other demanding threads at their next safepoint so structural store changes (adding or removing entities or components) are safe until `endExclusive`.
/// Holds nest on the same thread; hold briefly without demanding queries or taking entity locks.
///
/// Params:
///   engine = Target query engine.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// static import ecrs.registry;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// beginExclusive(engine);
/// immutable entity = ecrs.context.addEntity(store);
/// endExclusive(engine);
/// assert(entity != ecrs.registry.invalidEntity);
/// ---
void beginExclusive(ref QueryEngine engine) {
	assert(exclusiveDepth == 0 || exclusiveEngine is &engine, "cannot nest exclusive section of one engine inside another");
	if (exclusiveDepth++) return;
	exclusiveEngine = &engine;
	bc.gate.beginExclusive(engine.gate, sharing(engine) ? bc.gate.GateRole.sharing : bc.gate.GateRole.outside);
	ecrs.context.beginExclusive(*engine.store);
	assert(ecrs.context.inExclusive(*engine.store), "store entered exclusive mode");
}

/// Leaves `engine`'s exclusive section paired with `beginExclusive`.
///
/// Params:
///   engine = Target query engine.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// beginExclusive(engine);
/// endExclusive(engine);
/// ---
void endExclusive(ref QueryEngine engine) {
	assert(exclusiveDepth > 0, "endExclusive requires matching beginExclusive");
	assert(exclusiveEngine is &engine, "endExclusive matches the active exclusive engine");
	if (--exclusiveDepth) return;
	exclusiveEngine = null;
	assert(ecrs.context.inExclusive(*engine.store), "store is still in exclusive mode before release");
	ecrs.context.endExclusive(*engine.store);
	bc.gate.endExclusive(engine.gate, sharing(engine) ? bc.gate.GateRole.sharing : bc.gate.GateRole.outside);
}

// wrapper: exposes striped per-entity lock for host shared-component logs without leaking package-private entityLocks
/// Returns the striped spinlock protecting shared per-entity components (such as `ReadBy` or host effect logs) on `entity`.
/// Hold the returned lock only briefly, never across a query demand or `beginExclusive`.
///
/// Params:
///   engine = Target query engine.
///   entity = Entity whose stripe lock to return.
///
/// Returns: Pointer to the striped `bc.spinlock.SpinLock`.
///
/// Examples:
/// ---
/// static import bc.spinlock;
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// auto lock = entityLock(engine, 1);
/// bc.spinlock.lockForReading(*lock);
/// bc.spinlock.unlockForReading(*lock);
/// ---
bc.spinlock.SpinLock* entityLock(ref QueryEngine engine, ecrs.registry.EntityId entity) {
	return &bc.spinlock.striped.stripeFor(engine.entityLocks, entity);
}


// --- creation, validation, and teardown --------------------------------------

/// Returns a default-initialized `QueryEngine` pre-configured with `reportHooks`, usable as a compile-time field initializer in host engine wrappers.
///
/// Params:
///   reportHooks = Host report-replay callbacks, or null.
///
/// Returns: Default-initialized `QueryEngine` with `reportHooks` assigned.
///
/// Examples:
/// ---
/// immutable ReportHooks hooks;
/// auto engine = withReportHooks(&hooks);
/// assert(engine.reportHooks is &hooks);
/// ---
QueryEngine withReportHooks(const(ReportHooks)* reportHooks) {
	QueryEngine result;
	result.reportHooks = reportHooks;
	return result;
}

/// Initializes `engine` in place on `store` (which must outlive `engine`) with optional `reportHooks`.
///
/// Params:
///   engine = Engine storage to initialize.
///   store = Backing ECRS store.
///   reportHooks = Optional host report-replay callbacks, or null.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// QueryEngine engine;
/// initialize(engine, store);
/// scope(exit) free(engine);
/// assert(engine.revision == 1);
/// ---
void initialize(ref QueryEngine engine, ref ecrs.context.Context store, const(ReportHooks)* reportHooks = null) {
	engine = QueryEngine.init;
	engine.store = &store;
	engine.reportHooks = reportHooks;
	assert(engine.revision >= 1, "engine starts at revision 1 or greater");
	assert(engine.depthLimit == defaultDepthLimit, "engine starts with default depth limit");
}

/// Creates a `QueryEngine` bound to `store` (which must outlive it) with optional `reportHooks`.
///
/// Params:
///   store = Backing ECRS store.
///   reportHooks = Optional host report-replay callbacks, or null.
///
/// Returns: Initialized `QueryEngine`; release with `free`.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(engine.revision == 1);
/// ---
QueryEngine create(ref ecrs.context.Context store, const(ReportHooks)* reportHooks = null) {
	QueryEngine result;
	initialize(result, store, reportHooks);
	return result;
}

/// Checks structural invariants of `engine`.
///
/// Params:
///   engine = Engine to inspect.
///
/// Returns: True when `engine` has a non-null store, nonzero revision, positive depth limit, and valid thread count.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(validateInvariants(engine));
/// ---
bool validateInvariants(ref const QueryEngine engine) @trusted {
	if (engine.store is null) return false;
	if (engine.revision == 0) return false;
	if (engine.depthLimit == 0) return false;
	return core.atomic.atomicLoad(bc.platform.asShared(*cast(uint*) &engine.ownerIdsIssued)) <= maxThreads;
}

/// Releases memory owned directly by `engine` (stale queue and change log); query entities remain in `store`.
///
/// Params:
///   engine = Engine to release.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// free(engine);
/// ---
void free(ref QueryEngine engine) {
	assert(core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0, "cannot free engine while threads demand");
	assert(!attached(engine) || !local.holding, "cannot free engine this thread still reads");
	fp.dynarray.free(bc.monitor.write(engine.staleQueue).value);
	fp.dynarray.free(bc.monitor.write(engine.changes).value.entries);
}


// --- helpers -----------------------------------------------------------------

version (WebAssembly)
	private enum size_t platformDepthLimit = 48;
else
	private enum size_t platformDepthLimit = 4096;

package(ecrs.query) bool keysEqual(Q)(ref const Q.Key first, ref const Q.Key second) {
	static if (__traits(hasMember, Q, "keyEqual")) return Q.keyEqual(first, second);
	else return fp.lifecycle.equal(first, second);
}

package(ecrs.query) size_t keyHash(Q)(ref const Q.Key key) @trusted {
	static if (__traits(hasMember, Q, "keyEqual")) {
		static assert(__traits(hasMember, Q, "keyHash"), Q.stringof ~ " declares keyEqual without keyHash");
		return Q.keyHash(key);
	} else return fp.lifecycle.contentHash(key);
}

package(ecrs.query) bool valuesEqual(Q)(ref const Q.Value first, ref const Q.Value second) {
	static if (__traits(hasMember, Q, "valueEqual")) return Q.valueEqual(first, second);
	else return fp.lifecycle.equal(first, second);
}

package(ecrs.query) struct TableEntry(Q) {
	mixin ecrs.relation.Relates!"query";
	Q.Key key;
}

package(ecrs.query) struct ByQueryKey(Q) {
	alias Slot = TableEntry!Q;
	alias Key = Q.Key;

	ref const(Q.Key) keyOf(return ref const TableEntry!Q slot) const @nogc nothrow { return slot.key; }
	size_t hash(ref const Q.Key key) const @nogc nothrow { return keyHash!Q(key); }
	bool equal(ref const Q.Key first, ref const Q.Key second) const @nogc nothrow {
		immutable same = keysEqual!Q(first, second);
		assert(!same || keyHash!Q(first) == keyHash!Q(second), "equal keys must hash identically");
		return same;
	}
}

package(ecrs.query) struct TableState(Q) {
	fp.hashtable.HashTable!(TableEntry!Q) table;
	bool stale = false;
	ecrs.relation.Relation!(ecrs.relation.dynamicArity) spareQueries;
	size_t lastSpareBatch = 0;
}

package(ecrs.query) enum size_t notRunning = fp.pointer.notFound;

package(ecrs.query) struct FallbackSlot {
	void* value;
	void function(void*) @nogc nothrow destroy;
}

package(ecrs.query) void freeFallback(T)(void* ptr) @nogc nothrow {
	auto slot = cast(T*) ptr;
	fp.lifecycle.endLifetime(*slot);
	fp.pointer.free(slot);
}

package(ecrs.query) void freeFallbacks(ref fp.dynarray.DynamicArray!FallbackSlot slots) @nogc nothrow {
	foreach (ref entry; fp.dynarray.slice(slots)) entry.destroy(entry.value);
	fp.dynarray.free(slots);
}

package(ecrs.query) struct Frame {
	size_t created;
	size_t head = notRunning;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) provisional;
	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) reporting;
	fp.dynarray.DynamicArray!FallbackSlot fallbacks;
	ecrs.registry.EntityId query;
	bool cycle;
	bool usedAsHead;
	bool refused;
	bool reportsDeferredBelow;
}

package(ecrs.query) __gshared size_t serials;

package(ecrs.query) struct ThreadState {
	size_t serial;
	uint self;
	fp.dynarray.DynamicArray!Frame stack;
	size_t depth;
	bool holding;
	bool abandoned;
}

package(ecrs.query) ThreadState local;
package(ecrs.query) bool deferringReports;
package(ecrs.query) size_t exclusiveDepth;
package(ecrs.query) QueryEngine* exclusiveEngine;

package(ecrs.query) void attach(ref QueryEngine engine) {
	static assert(ecrs.registry.invalidEntity == 0, "waitingOn starts initialized to invalidEntity");
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.engineSerial)) == 0)
		cast(void) core.atomic.cas(&bc.platform.asShared(engine.engineSerial), size_t(0), core.atomic.atomicOp!"+="(bc.platform.asShared(serials), 1));
	immutable serial = core.atomic.atomicLoad(bc.platform.asShared(engine.engineSerial));
	if (local.serial == serial) return;
	assert(fp.dynarray.size(local.stack) == 0, "cannot demand on one engine inside a query of another");
	immutable threadAddress = cast(size_t) &local;
	uint self = 0;
	foreach (i; 0 .. maxThreads) {
		if (core.atomic.cas(&bc.platform.asShared(engine.ownerThreads[i]), size_t(0), threadAddress)) {
			self = cast(uint) (i + 1);
			break;
		}
	}
	assert(self != 0, "more threads demanding simultaneously than maxThreads");
	uint issued = core.atomic.atomicLoad(bc.platform.asShared(engine.ownerIdsIssued));
	while (self > issued && !core.atomic.cas(&bc.platform.asShared(engine.ownerIdsIssued), issued, self))
		issued = core.atomic.atomicLoad(bc.platform.asShared(engine.ownerIdsIssued));
	local = ThreadState(serial, self);
	assert(self >= 1, "owner id is at least 1");
	assert(self <= maxThreads, "owner id stays within maxThreads");
	assert(attached(engine), "thread attached to engine serial");
}

package(ecrs.query) void detach(ref QueryEngine engine) {
	assert(attached(engine), "cannot detach thread not attached to this engine");
	immutable slot = local.self - 1;
	local.serial = 0;
	local.self = 0;
	core.atomic.atomicStore(bc.platform.asShared(engine.ownerThreads[slot]), size_t(0));
}

package(ecrs.query) bool attached(ref QueryEngine engine) {
	assert(local.serial == 0 || local.self >= 1, "attached thread has nonzero owner id");
	return local.serial != 0 && local.serial == core.atomic.atomicLoad(bc.platform.asShared(engine.engineSerial));
}

package(ecrs.query) bool sharing(ref QueryEngine engine) {
	assert(!local.holding || local.serial != 0, "holding thread is attached to an engine");
	return attached(engine) && local.holding;
}

package(ecrs.query) void safepoint(ref QueryEngine engine) {
	if (sharing(engine)) bc.gate.yieldToExclusive(engine.gate);
}

package(ecrs.query) bool tryRunAlone(ref QueryEngine engine) {
	if (!core.atomic.cas(&bc.platform.asShared(engine.demandsBlocked), false, true)) return false;
	if (core.atomic.atomicLoad(bc.platform.asShared(engine.demandingThreads)) == 0) return true;
	core.atomic.atomicStore(bc.platform.asShared(engine.demandsBlocked), false);
	return false;
}

package(ecrs.query) void joinDemand(ref QueryEngine engine) {
	assert(!local.holding, "cannot join a demand this thread already holds");
	attach(engine);
	core.atomic.atomicOp!"+="(bc.platform.asShared(engine.demandingThreads), 1);
	bc.gate.enterShared(engine.gate);
	local.holding = true;
	local.abandoned = false;
	assert(sharing(engine), "thread now shares engine gate");
}

package(ecrs.query) void leaveDemand(ref QueryEngine engine) {
	assert(sharing(engine), "cannot leave a demand this thread does not hold");
	local.holding = false;
	bc.gate.leaveShared(engine.gate);
	core.atomic.atomicOp!"-="(bc.platform.asShared(engine.demandingThreads), 1);
	assert(fp.dynarray.size(local.stack) == 0, "cannot leave demand with queries still running");
	fp.dynarray.free(local.stack);
	detach(engine);
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Engine creation, invariants, host wrapper casting, exclusive sections, and striped entity locks.
	struct CustomHost {
		QueryEngine base;
		alias base this;
		int marker = 42;
	}
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	CustomHost host;
	initialize(host.base, store);
	scope(exit) free(host.base);
	assert(validateInvariants(host.base), "initialized engine satisfies invariants");
	assert(&baseEngine(host) is &host.base, "baseEngine returns embedded QueryEngine");
	assert(hostEngine!CustomHost(host.base).marker == 42, "hostEngine recovers enclosing wrapper at offset 0");

	beginExclusive(host.base);
	beginExclusive(host.base);
	immutable entity = ecrs.context.addEntity(store);
	endExclusive(host.base);
	endExclusive(host.base);
	assert(entity != ecrs.registry.invalidEntity, "entity created inside nested exclusive section");

	auto lock = entityLock(host.base, entity);
	bc.spinlock.lockForWriting(*lock);
	bc.spinlock.unlockForWriting(*lock);

	QueryEngine uninitialized;
	assert(!validateInvariants(uninitialized), "engine with null store fails invariants");
	uninitialized.store = &store;
	uninitialized.revision = 0;
	assert(!validateInvariants(uninitialized), "engine with revision 0 fails invariants");
	uninitialized.revision = 1;
	uninitialized.depthLimit = 0;
	assert(!validateInvariants(uninitialized), "engine with depthLimit 0 fails invariants");
}
