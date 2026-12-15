/// ECRS components carried by query entities: revisions, dependency lists, owned outputs, provenance, running claims, system state, and type-erased query hooks.
/// Every component holding entity ids mixes in `ecrs.relation.Relates` or forwards `remapEntities` to one that does so `ecrs.context.reorderEntities` and `ecrs.context.compact` update them automatically.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// immutable origin = ecrs.context.addEntity(store);
/// immutable made = ecrs.context.addEntity(store);
/// ecrs.context.addComponent!Provenance(store, made).origin = origin;
/// assert(ecrs.context.getComponent!Provenance(store, made).origin == origin);
/// ---
module ecrs.query.components;

static import ecrs.context;
static import ecrs.query.types;
static import ecrs.registry;
static import ecrs.relation;
static import fp.dynarray;
static import fp.lifecycle;
static import fp.pointer;
static import fp.string;


@nogc nothrow:


// --- revisions and dependencies ----------------------------------------------

/// Revision in which an entity last changed: set on inputs by `ecrs.query.markChanged`, and on a query entity whenever a run changes its value or produced outputs.
struct ChangedAt {
	ecrs.query.types.Revision revision; /// Last revision in which this entity changed.
}

/// Revision in which a query entity's memoized value was last confirmed current, packed with its staleness flag and diagnostic-replay summary flags.
struct Verification {
	/// Packed atomic state: bits 1..63 hold the verified revision, bit 0 holds the stale flag.
	/// Updated atomically so staleness marking and verification never race.
	ulong state;
	/// Whether this query or any dependency below it currently holds recorded reports to replay on reuse (accessed atomically).
	bool reports;
	/// Whether any dependency below this query holds recorded reports, requiring a walk of `ReportingReads` on reuse (accessed atomically).
	bool reportsBelow;

	/// The revision this query was last verified in (0 if never verified).
	///
	/// Returns: Verified revision number.
	@property ecrs.query.types.Revision revision() const @nogc nothrow {
		return state >> 1;
	}

	/// Whether an upstream dependency change marked this query stale since its last verification.
	///
	/// Returns: True when marked stale.
	@property bool stale() const @nogc nothrow {
		return (state & 1) != 0;
	}
}

/// Entities and upstream query entities that a query read during its last run.
struct Reads {
	mixin ecrs.relation.Relates;
}

/// Ordered subset of a query's dependencies that hold reports (or have a transitive dependency that does), walked during memo reuse to replay reports in deterministic order.
struct ReportingReads {
	mixin ecrs.relation.Relates;
}

/// Reverse dependency list of query entities that read this entity, enabling push staleness via `ecrs.query.markReadersStale`.
/// May conservatively retain a query that no longer reads this entity, costing at most one re-validation.
struct ReadBy {
	mixin ecrs.relation.Relates;
}


// --- outputs and provenance --------------------------------------------------

/// Strips what query `owner` wrote of component `component` on `entity` (either the whole component or `owner`'s entries in a shared component).
alias StripFunction = void function(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow;

/// Hashes what query `owner` wrote of component `component` on `entity` so unchanged outputs preserve early cutoff.
alias HashFunction = size_t function(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow;

/// Descriptor for one component written by a query onto `entity`, pairing its libECRS component id with its strip and hash callbacks.
struct Output {
	size_t component; /// libECRS component id written.
	StripFunction strip; /// Callback removing what the owner wrote.
	HashFunction hash; /// Callback hashing what the owner wrote for early cutoff.
	mixin ecrs.relation.Relates!"entity";
}

/// All components written by a query during its last run (stripped before re-execution or eviction) plus the combined hash of their contents for early cutoff.
struct Outputs {
	mixin ecrs.relation.RelatesEach!(Output, "items");
	size_t hash = 0; /// Combined content hash compared during early cutoff.
}

/// Entities created by a query during its runs, indexed by creation sequence number so re-runs reuse the same entity ids.
struct CreatedEntities {
	mixin ecrs.relation.Relates;
}

/// Origin entity from which a query-created entity was derived, allowing diagnostics and source lookups to trace provenance.
struct Provenance {
	mixin ecrs.relation.Relates!"origin";
}


// --- running and cycle state -------------------------------------------------

/// Marks a finished query whose value rests on a running cycle head's `cycleFallback` until `head` finishes and confirms or resets it.
struct ProvisionalOn {
	mixin ecrs.relation.Relates!"head";
}

/// Tag component marking a query whose last run participated in a cycle so later revisions re-run rather than skipping validation.
struct InCycle {
	enum isTag = true; /// Zero-size tag marker for `libECRS`.
}

/// Per-query execution claim tracking which thread owns the query and where it sits on that thread's active stack.
struct Claim {
	size_t frame = fp.pointer.notFound; /// Index in the owning thread's stack while computing, or `fp.pointer.notFound` otherwise.
	/// Owner id (`1 .. maxThreads`) of the thread currently running or validating this query, or `0` if unclaimed (accessed atomically).
	uint owner;
	/// True when a worker withheld this query's (or a descendant's) reports for deterministic replay on the calling thread (accessed atomically).
	bool reportsDeferred;
}


// --- incremental system state ------------------------------------------------

/// Singleton state for incremental query system `S`: entities queued for its next run, last completed revision, and change-log cursor.
///
/// Params:
///   S = System type conforming to `ecrs.query.schedules.isSystem`.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// static import ecrs.registry;
/// struct Tracked {
/// 	alias Tag = int;
/// 	static bool run(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId entity) @nogc nothrow { return true; }
/// }
/// SystemState!Tracked state;
/// assert(state.lastRunRevision == 0);
/// ---
struct SystemState(S) {
	mixin ecrs.relation.Relates; /// Entities queued for the next run (stale memos plus reporting memos).
	ecrs.query.types.Revision lastRunRevision; /// Revision of the last full or incremental run (`0` forces a full domain scan).
	size_t cursor; /// Change-log cursor read on the next run via `ecrs.query.changesSince`.
}


// --- type-erased hooks and typed key/value components ------------------------

/// Brings query entity `queryEntity` up to date, re-running it if needed.
/// Returns false when already running on this thread, past `depthLimit`, or failed due to allocation refusal.
alias BringUpToDateFunction = bool function(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Discards query entity `queryEntity`'s memoized value, produced outputs, created entities, and reports so the next demand recomputes it.
alias ResetFunction = void function(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Notifies a query type declaring `onStale` that `queryEntity` went stale during `revalidateStale`.
alias StaleFunction = void function(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow;

/// Appends a human-readable description of `queryEntity` (such as `Double(21)`) to `output`.
/// Returns false if `output` could not grow.
alias AppendDescriptionFunction = bool function(ref ecrs.query.types.QueryEngine engine, ecrs.registry.EntityId queryEntity, ref fp.string.String output) @nogc nothrow;

/// Marks an entity as a query instance and stores its type-erased validation, reset, formatting, and staleness callbacks.
struct Hooks {
	BringUpToDateFunction bringUpToDate; /// Re-validates or re-runs the query entity.
	ResetFunction reset; /// Evicts the query entity's memoized state.
	AppendDescriptionFunction appendDescription; /// Formats the query name and key for diagnostics.
	StaleFunction stale; /// Optional `onStale` callback, or null.
}

/// Key component carried by each query entity of type `Q`.
///
/// Params:
///   Q = Query type.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// struct Identity {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return key; }
/// }
/// QueryKey!Identity entry;
/// entry.key = 3;
/// assert(entry.key == 3);
/// ---
struct QueryKey(Q) {
	Q.Key key; /// Key identifying this query entity.

	static if (ecrs.registry.hasRemapEntities!(Q.Key))
	/// Forwards entity remapping to `Q.Key.remapEntities`.
	///
	/// Params:
	///   self = Key component to remap in place.
	///   remap = Dense old-to-new entity mapping.
	///
	/// Examples:
	/// ---
	/// static import ecrs.query.types;
	/// static import ecrs.registry;
	/// static import ecrs.relation;
	/// struct Pick {
	/// 	alias Key = ecrs.relation.Relation!1;
	/// 	alias Value = int;
	/// 	static int compute(ref ecrs.query.types.QueryEngine engine, Key key) @nogc nothrow { return 0; }
	/// }
	/// auto entry = QueryKey!Pick(Pick.Key([1]));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 7];
	/// QueryKey!Pick.remapEntities(entry, remap[]);
	/// assert(entry.key.related[0] == 7);
	/// ---
	static void remapEntities(ref QueryKey self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		Q.Key.remapEntities(self.key, remap);
	}
}

/// Memoized value component carried by each query entity of type `Q`.
///
/// Params:
///   Q = Query type.
///
/// Examples:
/// ---
/// static import ecrs.query.types;
/// struct Constant {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return 1; }
/// }
/// QueryValue!Constant stored;
/// stored.value = 1;
/// assert(stored.value == 1);
/// ---
struct QueryValue(Q) {
	Q.Value value; /// Memoized answer produced by `Q.compute`.

	static if (ecrs.registry.hasRemapEntities!(Q.Value))
	/// Forwards entity remapping to `Q.Value.remapEntities`.
	///
	/// Params:
	///   self = Value component to remap in place.
	///   remap = Dense old-to-new entity mapping.
	///
	/// Examples:
	/// ---
	/// static import ecrs.query.types;
	/// static import ecrs.registry;
	/// static import ecrs.relation;
	/// struct Forward {
	/// 	alias Key = int;
	/// 	alias Value = ecrs.relation.Relation!1;
	/// 	static Value compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return Value([1]); }
	/// }
	/// auto stored = QueryValue!Forward(Forward.Value([1]));
	/// immutable ecrs.registry.EntityId[2] remap = [0, 7];
	/// QueryValue!Forward.remapEntities(stored, remap[]);
	/// assert(stored.value.related[0] == 7);
	/// ---
	static void remapEntities(ref QueryValue self, const(ecrs.registry.EntityId)[] remap) @nogc nothrow {
		Q.Value.remapEntities(self.value, remap);
	}

	static if (!fp.lifecycle.isBitMoveable!(Q.Value))
	/// Releases owned memory in `value` when the component is removed.
	///
	/// Examples:
	/// ---
	/// static import ecrs.query.types;
	/// static import fp.dynarray;
	/// struct Owning {
	/// 	fp.dynarray.DynamicArray!int items;
	/// 	void finalize() @nogc nothrow { fp.dynarray.free(items); }
	/// }
	/// struct Listed {
	/// 	alias Key = int;
	/// 	alias Value = Owning;
	/// 	static Owning compute(ref ecrs.query.types.QueryEngine engine, int key) @nogc nothrow { return Owning.init; }
	/// 	static bool valueEqual(ref const Owning first, ref const Owning second) @nogc nothrow { return true; }
	/// }
	/// QueryValue!Listed stored;
	/// stored.finalize();
	/// ---
	void finalize() @nogc nothrow {
		fp.lifecycle.endLifetime(value);
	}
}


// --- tests -------------------------------------------------------------------

@system unittest {
	// Every query component holding entity ids exposes an `@nogc nothrow` remap hook for E-Remap.
	static assert(ecrs.registry.hasRemapEntities!Reads, "Reads remaps entity ids");
	static assert(ecrs.registry.hasRemapEntities!ReportingReads, "ReportingReads remaps entity ids");
	static assert(ecrs.registry.hasRemapEntities!ReadBy, "ReadBy remaps entity ids");
	static assert(ecrs.registry.hasRemapEntities!Outputs, "Outputs remaps entity ids");
	static assert(ecrs.registry.hasRemapEntities!CreatedEntities, "CreatedEntities remaps entity ids");
	static assert(ecrs.registry.hasRemapEntities!Provenance, "Provenance remaps entity ids");
	static assert(ecrs.registry.hasRemapEntities!ProvisionalOn, "ProvisionalOn remaps entity ids");
	Verification state;
	assert(state.revision == 0, "fresh Verification starts at revision 0");
	assert(!state.stale, "fresh Verification starts not stale");
	state.state = (ecrs.query.types.Revision(3) << 1) | 1;
	assert(state.revision == 3, "Verification unpacks revision");
	assert(state.stale, "Verification unpacks stale flag");
}
