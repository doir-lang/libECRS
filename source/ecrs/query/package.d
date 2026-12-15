/// Demand-driven incremental query engine over `ecrs.context.Context`, with Salsa-style revisions, push staleness, early cutoff, cycle handling, concurrent demands, and memoized incremental systems.
///
/// Every query instance is an ECRS entity: its key (`QueryKey!Q`), memoized value (`QueryValue!Q`), dependencies (`Reads`, `ReadBy`, `ReportingReads`), outputs (`Outputs`), created entities (`CreatedEntities`, `Provenance`), and revision state (`ChangedAt`, `Verification`, `Claim`) are plain ECRS components, so `ecrs.query.renumber` and `ecrs.query.compact` remap them alongside user data (`E-Remap`).
///
/// A query type `Q` is a struct declaring `Key` (bit-moveable), `Value`, and `static Value compute(ref Engine, Key) @nogc nothrow`, where `Engine` is either `QueryEngine` or a host wrapper struct embedding `QueryEngine` as its first field (`offsetof == 0`).
/// `Key` and `Value` are compared and hashed via `fp.lifecycle.equal` and `fp.lifecycle.contentHash` unless `Q` declares `keyEqual`/`keyHash` or `valueEqual`.
/// `Q` may also declare `cycleFallback(ref Engine, Key)`, `describeKey(ref const Key, ref fp.string.String)`, and `onStale(ref Engine, Key)`.
///
/// Hosts that collect diagnostics or other side-effect reports attach a `ReportHooks` table to `QueryEngine.reportHooks` so the engine replays reports deterministically across cached memos and parallel `demandEach` batches without depending on any diagnostic renderer.
///
/// Examples:
/// ---
/// static import ecrs.context;
/// struct Double {
/// 	alias Key = int;
/// 	alias Value = int;
/// 	static int compute(ref QueryEngine engine, int key) @nogc nothrow { return key * 2; }
/// }
/// auto store = ecrs.context.create();
/// scope(exit) ecrs.context.free(store);
/// auto engine = create(store);
/// scope(exit) free(engine);
/// assert(*query!Double(engine, 21) == 42);
/// ---
module ecrs.query;

public import ecrs.query.components;
public import ecrs.query.execution;
public import ecrs.query.runtime;
public import ecrs.query.schedules;
public import ecrs.query.types;
