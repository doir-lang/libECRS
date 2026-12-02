/// Composable schedules and systems for running passes over a `Context`, either sequentially or in parallel on a `bc.threadpool`.
///
/// A schedule is any callable returning `bool` (`true` on success, `false` on failure) that accepts either `ref Context` or `ref Owner`, where an owner is any struct holding a `context` field (or alias to one).
/// Use `sequential!step` and `parallel!step` to turn a per-entity or per-item function into a schedule.
/// Combine schedules with `sequential`, `parallel`, `untilStable`, `whenChanged`, and `concurrentWrites`; combinators can be nested arbitrarily and preserve internal state (such as `whenChanged`'s last seen generation).
///
/// When a combinator runs over an owner struct, each inner schedule receives the owner if it accepts it, or `owner.context` otherwise, so plain `ref Context` schedules work seamlessly inside owner pipelines.
module ecrs.schedules;

static import bc.threadpool;
static import ecrs.context;
import ecrs.context : beginConcurrentWrites, endConcurrentWrites, enterParallel, entities, entityCount, exitParallel, generation, inParallel;
static import ecrs.registry;
static import fp.dynarray;
import fp.dynarray : slice;
static import std.traits;

@nogc nothrow:


// --- public types and traits -------------------------------------------------

/// Function-pointer type for a simple schedule taking `ref Context`.
/// Combinators also accept callable structs and owner-taking schedules (see `isSchedule`).
alias ScheduleFunction = bool function(ref ecrs.context.Context) @nogc nothrow;

/// Evaluates to `true` if `T` is a wrapper struct exposing a `context` field (either `Context` or `Context*`).
/// If your struct names its context field something else, add `alias context = store;` so combinators can find it.
///
/// Examples:
/// ---
/// static struct Game { ecrs.context.Context context; }
/// static struct Engine { ecrs.context.Context* store; alias context = store; }
/// static assert(isContextLike!Game);
/// static assert(isContextLike!Engine);
/// static assert(!isContextLike!int);
/// ---
enum isContextLike(T) = !is(immutable T == immutable ecrs.context.Context)
	&& __traits(hasMember, T, "context")
	&& (is(typeof(T.context) == ecrs.context.Context) || is(typeof(T.context) == ecrs.context.Context*));

/// Evaluates to `true` if `C` is either `Context` itself or a context-owning struct (`isContextLike!C`).
///
/// Examples:
/// ---
/// static struct Game { ecrs.context.Context context; }
/// static assert(isOwner!(ecrs.context.Context));
/// static assert(isOwner!Game);
/// static assert(!isOwner!int);
/// ---
enum isOwner(C) = is(C == ecrs.context.Context) || isContextLike!C;

/// Returns a reference to the `Context` itself (if `owner` is a `Context`) or to `owner.context` (dereferencing it if it is a pointer).
///
/// Params:
///   owner = Context or owner holding a context.
///
/// Returns: Reference to the underlying `Context`.
///
/// Examples:
/// ---
/// static struct Engine { ecrs.context.Context* store; alias context = store; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// auto engine = Engine(&context);
/// assert(&contextOf(engine) is &context);
/// assert(&contextOf(context) is &context);
/// ---
ref ecrs.context.Context contextOf(C)(return ref C owner) if (isOwner!C) {
	static if (is(C == ecrs.context.Context)) return owner;
	else static if (is(typeof(owner.context) == ecrs.context.Context*)) {
		assert(owner.context !is null, "owner holds null context pointer");
		return *owner.context;
	} else return owner.context;
}

/// Evaluates to `true` if `S` can be called as a schedule (a callable taking `ref Context` or `ref Owner` and returning `bool`, or a struct with `opCall`).
///
/// Params:
///   S = Candidate schedule type to check.
///
/// Examples:
/// ---
/// static bool step(ref ecrs.context.Context) @nogc nothrow { return true; }
/// static assert(isSchedule!(typeof(&step)));
/// static assert(!isSchedule!int);
/// ---
template isSchedule(S) {
	static if (__traits(compiles, (ref S schedule, ref ecrs.context.Context context) { bool result = schedule(context); }))
		enum isSchedule = true;
	else static if (is(S == struct) && __traits(hasMember, S, "opCall"))
		enum isSchedule = true;
	else static if (std.traits.isCallable!S && __traits(compiles, std.traits.Parameters!S))
		enum isSchedule = is(std.traits.ReturnType!S == bool) && std.traits.Parameters!S.length == 1 && isContextLike!(std.traits.Parameters!S[0]);
	else
		enum isSchedule = false;
}


// --- sequential systems ------------------------------------------------------

/// Runs `step` sequentially over every live entity or slice item, stopping on the first `false` return:
///
/// - `sequential!step(owner)` calls `bool step(ref Context, EntityId)` on each live entity.
/// - `sequential!step(owner, items)` calls `bool step(ref Context, ref T)` on each element of `items`.
/// - `sequential!step()` and `sequential!step(items)` return a reusable schedule struct instead of running immediately (`items` must outlive the struct).
///
/// Both `owner` and `step` may use either `Context` or an owner struct.
///
/// Params:
///   step = Per-item step callable.
///
/// Examples:
/// ---
/// static bool visit(ref ecrs.context.Context, ecrs.registry.EntityId) @nogc nothrow { return true; }
/// static bool positive(ref ecrs.context.Context, ref int item) @nogc nothrow { return item > 0; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// int[3] items = [1, 2, -3];
/// assert(sequential!visit(context));
/// assert(sequential!visit()(context));
/// assert(sequential!positive(context, items[0 .. 2]));
/// assert(!sequential!positive(context, items[]));
/// assert(sequential!positive(items[0 .. 2])(context));
/// ---
template sequential(alias step) {
	bool sequential(C)(ref C owner) if (isOwner!C) {
		foreach (entity; contextOf(owner).entities)
			if (!callOver!step(owner, entity))
				return false;
		return true;
	}

	bool sequential(C, T)(ref C owner, T[] items) if (isOwner!C) {
		assert(items.ptr !is null || items.length == 0, "slice with length but null pointer");

		foreach (ref item; items)
			if (!callOver!step(owner, item))
				return false;
		return true;
	}

	SequentialEntities!step sequential()() {
		return SequentialEntities!step();
	}

	SequentialItems!(step, T) sequential(T)(T[] items) {
		assert(items.ptr !is null || items.length == 0, "slice with length but null pointer");

		return SequentialItems!(step, T)(items);
	}
}

/// `sequential!step` over every entity as a copyable struct, from `sequential!step()`.
///
/// Params:
///   step = Per-item step callable.
///
/// Examples:
/// ---
/// static bool visit(ref ecrs.context.Context, ecrs.registry.EntityId) @nogc nothrow { return true; }
/// SequentialEntities!visit pass = sequential!visit();
/// auto copy = pass;
/// ---
struct SequentialEntities(alias step) {
	@nogc nothrow:
	/// Runs the pass over `owner`, a `Context` or an owner.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if every entity step succeeded, or false on the first failure.
	///
	/// Examples:
	/// ---
	/// static bool visit(ref ecrs.context.Context, ecrs.registry.EntityId) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// assert(sequential!visit()(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .sequential!step(owner); }
}

/// `sequential!step` over a slice as a copyable struct, from `sequential!step(items)`; the slice must outlive it.
///
/// Params:
///   step = Per-item step callable.
///   T = Slice element type.
///
/// Examples:
/// ---
/// static bool positive(ref ecrs.context.Context, ref int item) @nogc nothrow { return item > 0; }
/// int[2] items = [1, 2];
/// SequentialItems!(positive, int) pass = sequential!positive(items[]);
/// auto copy = pass;
/// ---
struct SequentialItems(alias step, T) {
	/// Slice of items processed sequentially.
	T[] items;

	@nogc nothrow:
	/// Runs the pass over `owner`, a `Context` or an owner.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if every item step succeeded, or false on the first failure.
	///
	/// Examples:
	/// ---
	/// static bool positive(ref ecrs.context.Context, ref int item) @nogc nothrow { return item > 0; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// int[2] items = [1, 2];
	/// assert(sequential!positive(items[])(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .sequential!step(owner, items); }
}


// --- parallel systems --------------------------------------------------------

/// Runs `step` in parallel across `pool` (one job per entity or slice item) and returns `true` only if every call succeeded:
///
/// - `parallel!step(owner, pool)` calls `bool step(ref Context, EntityId)` on each live entity.
/// - `parallel!step(owner, pool, items)` calls `bool step(ref Context, ref T)` on each element of `items` (each job has exclusive access to its element).
/// - `parallel!step(pool)` and `parallel!step(pool, items)` return a reusable schedule struct (`items` must outlive the struct).
///
/// Unlike `sequential!step`, all items run even if an earlier one returns `false`.
/// Falls back to running inline when there are fewer than two items, when `pool` is null or single-threaded, when already inside a worker job of `pool`, or if job submission fails.
///
/// Params:
///   step = Per-item step callable.
///
/// Examples:
/// ---
/// static bool visit(ref ecrs.context.Context, ecrs.registry.EntityId) @nogc nothrow { return true; }
/// static bool double_(ref ecrs.context.Context, ref int item) @nogc nothrow { item *= 2; return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// auto pool = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(pool);
/// assert(parallel!visit(context, pool));
/// assert(parallel!visit(pool)(context));
/// int[3] items = [1, 2, 3];
/// assert(parallel!double_(context, pool, items[]));
/// assert(parallel!double_(pool, items[1 .. 2])(context));
/// assert(items == [2, 8, 6]);
/// ---
template parallel(alias step) {
	private bool andAllEntities(C)(ref C owner) {
		bool valid = true;
		foreach (entity; contextOf(owner).entities)
			valid &= callOver!step(owner, entity);
		return valid;
	}

	bool parallel(C)(ref C owner, bc.threadpool.ThreadPool* pool) @trusted if (isOwner!C) {
		// Marked even when it runs inline, so a structural change fails the same way whatever the pool size.
		contextOf(owner).enterParallel();
		scope(exit) contextOf(owner).exitParallel();
		if (!canDispatch(pool))
			return andAllEntities(owner);
		auto ids = fp.dynarray.create!(ecrs.registry.EntityId)(contextOf(owner).entityCount);
		scope(exit) fp.dynarray.free(ids);
		if (ids.isNull)
			return andAllEntities(owner);
		size_t filled = 0;
		foreach (entity; contextOf(owner).entities) ids[filled++] = entity;

		assert(filled == contextOf(owner).entityCount, "entity range disagrees with entity count");
		return dispatchItems!step(owner, pool, ids.slice);
	}

	bool parallel(C, T)(ref C owner, bc.threadpool.ThreadPool* pool, T[] items) if (isOwner!C) {
		assert(items.ptr !is null || items.length == 0, "slice with length but null pointer");

		contextOf(owner).enterParallel();
		scope(exit) contextOf(owner).exitParallel();
		return dispatchItems!step(owner, pool, items);
	}

	ParallelEntities!step parallel(bc.threadpool.ThreadPool* pool) {
		return ParallelEntities!step(pool);
	}

	ParallelItems!(step, T) parallel(T)(bc.threadpool.ThreadPool* pool, T[] items) {
		assert(items.ptr !is null || items.length == 0, "slice with length but null pointer");

		return ParallelItems!(step, T)(pool, items);
	}
}

/// `parallel!step` over every entity as a copyable struct, with its pool bound, from `parallel!step(pool)`.
///
/// Params:
///   step = Per-item step callable.
///
/// Examples:
/// ---
/// static bool visit(ref ecrs.context.Context, ecrs.registry.EntityId) @nogc nothrow { return true; }
/// ParallelEntities!visit pass = parallel!visit(null);
/// auto copy = pass;
/// ---
struct ParallelEntities(alias step) {
	/// Thread pool that dispatches entity jobs.
	bc.threadpool.ThreadPool* pool;

	@nogc nothrow:
	/// Runs the pass over `owner`, a `Context` or an owner.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if every entity step succeeded, or false if any failed.
	///
	/// Examples:
	/// ---
	/// static bool visit(ref ecrs.context.Context, ecrs.registry.EntityId) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// auto pool = bc.threadpool.create(2);
	/// scope(exit) bc.threadpool.free(pool);
	/// assert(parallel!visit(pool)(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .parallel!step(owner, pool); }
}

/// `parallel!step` over a slice as a copyable struct, with its pool and the slice bound, from `parallel!step(pool, items)`; the slice must outlive it.
///
/// Params:
///   step = Per-item step callable.
///   T = Slice element type.
///
/// Examples:
/// ---
/// static bool positive(ref ecrs.context.Context, ref int item) @nogc nothrow { return item > 0; }
/// int[2] items = [1, 2];
/// ParallelItems!(positive, int) pass = parallel!positive(null, items[]);
/// auto copy = pass;
/// ---
struct ParallelItems(alias step, T) {
	/// Thread pool that dispatches item jobs.
	bc.threadpool.ThreadPool* pool;
	/// Slice of items processed in parallel.
	T[] items;

	@nogc nothrow:
	/// Runs the pass over `owner`, a `Context` or an owner.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if every item step succeeded, or false if any failed.
	///
	/// Examples:
	/// ---
	/// static bool positive(ref ecrs.context.Context, ref int item) @nogc nothrow { return item > 0; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// auto pool = bc.threadpool.create(2);
	/// scope(exit) bc.threadpool.free(pool);
	/// int[2] items = [1, 2];
	/// assert(parallel!positive(pool, items[])(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .parallel!step(owner, pool, items); }
}


// --- schedule combinators ----------------------------------------------------

/// Runs `schedules` one after another in order, stopping at the first schedule that returns `false`.
/// Use this when later schedules depend on writes made by earlier ones.
///
/// Params:
///   owner = Context or owner holding a context.
///   schedules = Child schedules to execute.
///
/// Returns: True if every schedule succeeded, or false on the first failure.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// static bool fails(ref ecrs.context.Context) @nogc nothrow { return false; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(sequential(context, &succeeds, &succeeds));
/// assert(!sequential(context, &fails, &succeeds));
/// ---
bool sequential(C, Schedules...)(ref C owner, auto ref Schedules schedules) if (isOwner!C) {
	static foreach (schedule; schedules)
		if (!runOver(schedule, owner))
			return false;
	return true;
}

/// `sequential(Schedules...)` with its schedules bound, from `sequential(schedules)`: a copyable struct that is itself a schedule, so it can be stored, nested in another combinator, or run over an owner.
///
/// Params:
///   Schedules = Schedule types.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// Sequential!(typeof(&succeeds)) schedule = sequential(&succeeds);
/// auto copy = schedule;
/// ---
struct Sequential(Schedules...) {
	/// Child schedules executed in order.
	Schedules schedules;

	@nogc nothrow:
	/// Runs the schedules over `owner`, a `Context` or an owner.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if every schedule succeeded, or false on the first failure.
	///
	/// Examples:
	/// ---
	/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// assert(sequential(&succeeds)(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .sequential(owner, schedules); }
}

/// Ditto
///
/// Params:
///   schedules = Child schedules to execute.
///
/// Returns: Copyable `Sequential` combinator wrapping `schedules`.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// auto schedule = sequential(&succeeds, &succeeds);
/// assert(schedule(context));
/// ---
Sequential!Schedules sequential(Schedules...)(Schedules schedules) if (Schedules.length > 0 && allSchedules!Schedules) {
	return Sequential!Schedules(schedules);
}

/// Runs all `schedules` concurrently on `pool` and returns `true` only if every schedule succeeded.
/// All schedules run even if one fails; falls back to running inline in order if there are fewer than two schedules, `pool` is null or single-threaded, or submission fails.
///
/// Params:
///   owner = Context or owner holding a context.
///   pool = Optional thread pool for parallel execution.
///   schedules = Child schedules to execute.
///
/// Returns: True if every schedule succeeded, or false if any failed.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// auto pool = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(pool);
/// assert(parallel(context, pool, &succeeds, &succeeds));
/// ---
bool parallel(C, Schedules...)(ref C owner, bc.threadpool.ThreadPool* pool, auto ref Schedules schedules) @trusted if (isOwner!C) {
	contextOf(owner).enterParallel();
	scope(exit) contextOf(owner).exitParallel();
	static if (Schedules.length <= 1)
		return andAll(owner, schedules);
	else {
		if (!canDispatch(pool))
			return andAll(owner, schedules);

		ScheduleJob!C[Schedules.length] scheduleJobs;
		bc.threadpool.Job[Schedules.length] jobs;
		assert(contextOf(owner).inParallel, "dispatching schedules not marked parallel");
		static foreach (i, Schedule; Schedules) {
			scheduleJobs[i] = ScheduleJob!C(&schedules[i], &invokeSchedule!(Schedule, C), &owner, pool);
			jobs[i] = bc.threadpool.Job(&runSchedule!C, &scheduleJobs[i]);
		}
		// `run` blocks until every job finishes, so `schedules` outlives them.
		if (!bc.threadpool.run(pool, jobs[]))
			return andAll(owner, schedules);

		bool valid = true;
		foreach (i; 0 .. Schedules.length)
			valid &= scheduleJobs[i].result;
		return valid;
	}
}

/// `parallel(Schedules...)` with its pool and schedules bound, from `parallel(pool, schedules)`: a copyable struct that is itself a schedule, as `Sequential` is.
///
/// Params:
///   Schedules = Schedule types.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto pool = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(pool);
/// Parallel!(typeof(&succeeds)) schedule = parallel(pool, &succeeds);
/// auto copy = schedule;
/// ---
struct Parallel(Schedules...) {
	/// Thread pool that dispatches child schedules.
	bc.threadpool.ThreadPool* pool;
	/// Child schedules executed concurrently.
	Schedules schedules;

	@nogc nothrow:
	/// Runs the schedules over `owner`, a `Context` or an owner.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if every schedule succeeded, or false if any failed.
	///
	/// Examples:
	/// ---
	/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// auto pool = bc.threadpool.create(2);
	/// scope(exit) bc.threadpool.free(pool);
	/// assert(parallel(pool, &succeeds, &succeeds)(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .parallel(owner, pool, schedules); }
}

/// Ditto
///
/// Params:
///   pool = Optional thread pool for parallel execution.
///   schedules = Child schedules to execute.
///
/// Returns: Copyable `Parallel` combinator bound to `pool` and `schedules`.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// auto pool = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(pool);
/// auto schedule = parallel(pool, &succeeds, &succeeds);
/// assert(schedule(context));
/// ---
Parallel!Schedules parallel(Schedules...)(bc.threadpool.ThreadPool* pool, Schedules schedules) if (Schedules.length > 0 && allSchedules!Schedules) {
	return Parallel!Schedules(pool, schedules);
}


// --- change-driven combinators -----------------------------------------------

/// Repeats `schedule` until a full run makes no changes to any component in `watched` (or to any component at all when `watched` is null), as tracked by `ecrs.context.generation`.
/// Runs at least once, returns `false` immediately if any iteration fails, and returns `true` once a run leaves watched generations unchanged.
/// Note that mutable component lookups count as changes, so read-only checks inside `schedule` should use a `const` context.
///
/// Params:
///   owner = Context or owner holding a context.
///   schedule = Schedule to execute.
///   watched = Component ids watched for changes, or null for all.
///
/// Returns: True once a run makes no watched changes, or false if any run fails.
///
/// Examples:
/// ---
/// static bool countToThree(ref ecrs.context.Context context) @nogc nothrow {
/// 	auto entity = cast(ecrs.registry.EntityId) 1;
/// 	if (ecrs.context.getComponent!int(cast(const) context, entity) < 3) ++ecrs.context.getForWriting!int(context, entity);
/// 	return true;
/// }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// assert(ecrs.context.addComponent!int(context, ecrs.context.addEntity(context)) !is null);
/// assert(untilStable(context, &countToThree));
/// assert(ecrs.context.getComponent!int(context, 1) == 3);
/// ---
bool untilStable(C, Schedule)(ref C owner, auto ref Schedule schedule, const(ecrs.registry.ComponentId)[] watched = null) if (isOwner!C && isSchedule!Schedule) {
	while (true) {
		immutable before = watchedGeneration(contextOf(owner), watched);
		if (!runOver(schedule, owner)) return false;
		immutable after = watchedGeneration(contextOf(owner), watched);
		assert(after >= before, "generation went backwards");
		if (after == before) return true;
	}
}

/// `untilStable` with its schedule and watched components bound, from `untilStable(schedule, watched)`: a copyable struct that is itself a schedule, as `Sequential` is.
/// `watched` must outlive it.
///
/// Params:
///   Schedule = Schedule type.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// UntilStable!(typeof(&succeeds)) settle = untilStable(&succeeds);
/// auto copy = settle;
/// ---
struct UntilStable(Schedule) {
	/// Schedule repeated until watched generations stop changing.
	Schedule schedule;
	/// Component ids watched for changes, or null to watch all.
	const(ecrs.registry.ComponentId)[] watched;

	@nogc nothrow:
	/// Runs the schedule over `owner`, a `Context` or an owner, until it settles.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True once a run makes no watched changes, or false if any run fails.
	///
	/// Examples:
	/// ---
	/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// assert(untilStable(&succeeds)(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .untilStable(owner, schedule, watched); }
}

/// Ditto
///
/// Params:
///   schedule = Schedule to execute.
///   watched = Component ids watched for changes, or null for all.
///
/// Returns: Copyable `UntilStable` combinator wrapping `schedule`.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// immutable ecrs.registry.ComponentId[1] watched = [ecrs.registry.componentId!int()];
/// auto settle = untilStable(sequential(&succeeds), watched[]);
/// assert(settle(context));
/// ---
UntilStable!Schedule untilStable(Schedule)(Schedule schedule, const(ecrs.registry.ComponentId)[] watched = null) if (isSchedule!Schedule) {
	return UntilStable!Schedule(schedule, watched);
}

/// Initial sentinel value for `whenChanged`'s `seen` generation counter, ensuring the schedule runs on its first invocation.
enum size_t neverRan = size_t.max;

/// Runs `schedule` only if at least one component in `watched` (or any component when `watched` is null) has changed since the last successful run recorded in `seen`.
/// Initialize `seen` to `neverRan`; on a successful run `seen` is updated afterward so the schedule's own writes do not re-trigger it.
/// Returns `true` when skipped or when `schedule` succeeds; returns `false` without updating `seen` if `schedule` fails.
///
/// Params:
///   owner = Context or owner holding a context.
///   schedule = Schedule to execute.
///   seen = Last observed generation counter.
///   watched = Component ids watched for changes, or null for all.
///
/// Returns: True if skipped or the run succeeded, or false if the run failed.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// size_t seen = neverRan;
/// assert(whenChanged(context, &succeeds, seen));
/// assert(seen != neverRan);
/// assert(whenChanged(context, &succeeds, seen)); // skipped: nothing changed
/// ---
bool whenChanged(C, Schedule)(ref C owner, auto ref Schedule schedule, ref size_t seen, const(ecrs.registry.ComponentId)[] watched = null) if (isOwner!C && isSchedule!Schedule) {
	if (seen != neverRan && watchedGeneration(contextOf(owner), watched) == seen) return true;
	if (!runOver(schedule, owner)) return false;
	seen = watchedGeneration(contextOf(owner), watched);

	assert(seen != neverRan, "generation reads as neverRan");
	return true;
}

/// `whenChanged` with its schedule and watched components bound, from `whenChanged(schedule, watched)`: a copyable struct that is itself a schedule, as `Sequential` is, remembering its own last run, so each copy tracks changes separately.
/// `watched` must outlive it.
///
/// Params:
///   Schedule = Schedule type.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// WhenChanged!(typeof(&succeeds)) onChange = whenChanged(&succeeds);
/// auto copy = onChange;
/// ---
struct WhenChanged(Schedule) {
	/// Schedule run whenever watched generations change.
	Schedule schedule;
	/// Component ids watched for changes, or null to watch all.
	const(ecrs.registry.ComponentId)[] watched;
	/// Generation recorded after the last successful run.
	size_t seen = neverRan;

	@nogc nothrow:
	/// Runs the schedule over `owner`, a `Context` or an owner, if what it watches changed since it last ran.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: True if skipped or the run succeeded, or false if the run failed.
	///
	/// Examples:
	/// ---
	/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// auto onChange = whenChanged(&succeeds);
	/// assert(onChange(context));
	/// assert(onChange(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .whenChanged(owner, schedule, seen, watched); }
}

/// Ditto
///
/// Params:
///   schedule = Schedule to execute.
///   watched = Component ids watched for changes, or null for all.
///
/// Returns: Copyable `WhenChanged` combinator wrapping `schedule`.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// immutable ecrs.registry.ComponentId[1] watched = [ecrs.registry.componentId!int()];
/// auto schedule = sequential(whenChanged(&succeeds, watched[]), &succeeds);
/// assert(schedule(context));
/// ---
WhenChanged!Schedule whenChanged(Schedule)(Schedule schedule, const(ecrs.registry.ComponentId)[] watched = null) if (isSchedule!Schedule) {
	return WhenChanged!Schedule(schedule, watched);
}


// --- concurrent writes combinator --------------------------------------------

/// Runs `schedule` inside a `beginConcurrentWrites` / `endConcurrentWrites` phase so parallel jobs inside it can safely add, update, and remove components on their own entities.
/// Call `ecrs.context.reserveConcurrentAdds` beforehand for any component storage that parallel jobs will add to.
/// Must not be nested inside a parallel combinator or another `concurrentWrites` phase.
///
/// Params:
///   owner = Context or owner holding a context.
///   schedule = Schedule to execute.
///
/// Returns: Return value of `schedule`.
///
/// Examples:
/// ---
/// static bool tag(ref ecrs.context.Context context, ref ecrs.registry.EntityId entity) @nogc nothrow { return ecrs.context.addComponent!int(context, entity) !is null; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// ecrs.registry.EntityId[2] owned = [ecrs.context.addEntity(context), ecrs.context.addEntity(context)];
/// auto pool = bc.threadpool.create(2);
/// scope(exit) bc.threadpool.free(pool);
/// assert(ecrs.context.reserveConcurrentAdds!int(context, owned.length));
/// assert(concurrentWrites(context, parallel!tag(pool, owned[])));
/// assert(ecrs.context.hasComponent!int(context, owned[1]));
/// ---
bool concurrentWrites(C, Schedule)(ref C owner, auto ref Schedule schedule) if (isOwner!C && isSchedule!Schedule) {
	contextOf(owner).beginConcurrentWrites();
	scope(exit) contextOf(owner).endConcurrentWrites();
	return runOver(schedule, owner);
}

/// `concurrentWrites` with its schedule bound, from `concurrentWrites(schedule)`: a copyable struct that is itself a schedule, as `Sequential` is.
///
/// Params:
///   Schedule = Schedule type.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// ConcurrentWrites!(typeof(&succeeds)) phase = concurrentWrites(&succeeds);
/// auto copy = phase;
/// ---
struct ConcurrentWrites(Schedule) {
	/// Schedule run inside a concurrent-writes phase.
	Schedule schedule;

	@nogc nothrow:
	/// Runs the schedule over `owner`, a `Context` or an owner, within a concurrent-writes phase.
	///
	/// Params:
	///   owner = Context or owner holding a context.
	///
	/// Returns: Return value of `schedule`.
	///
	/// Examples:
	/// ---
	/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
	/// auto context = ecrs.context.create();
	/// scope(exit) ecrs.context.free(context);
	/// assert(concurrentWrites(&succeeds)(context));
	/// ---
	bool opCall(C)(ref C owner) if (isOwner!C) { return .concurrentWrites(owner, schedule); }
}

/// Ditto
///
/// Params:
///   schedule = Schedule to execute.
///
/// Returns: Copyable `ConcurrentWrites` combinator wrapping `schedule`.
///
/// Examples:
/// ---
/// static bool succeeds(ref ecrs.context.Context) @nogc nothrow { return true; }
/// auto context = ecrs.context.create();
/// scope(exit) ecrs.context.free(context);
/// auto schedule = sequential(&succeeds, concurrentWrites(&succeeds));
/// assert(schedule(context));
/// ---
ConcurrentWrites!Schedule concurrentWrites(Schedule)(Schedule schedule) if (isSchedule!Schedule) {
	return ConcurrentWrites!Schedule(schedule);
}


// --- helpers -----------------------------------------------------------------

private template allSchedules(Schedules...) {
	static if (Schedules.length == 0)
		enum allSchedules = true;
	else
		enum allSchedules = isSchedule!(Schedules[0]) && allSchedules!(Schedules[1 .. $]);
}

// Runs `schedule` over `owner`, or over the context it holds if `schedule` does not take it.
private bool runOver(S, C)(ref S schedule, ref C owner) {
	static if (__traits(compiles, schedule(owner))) return schedule(owner);
	else return schedule(contextOf(owner));
}

// Calls `step` with `owner` and `argument`, or with the context `owner` holds if `step` does not take it.
private bool callOver(alias step, C, A)(ref C owner, ref A argument) {
	static if (__traits(compiles, step(owner, argument))) return step(owner, argument);
	else return step(contextOf(owner), argument);
}

// The pool whose job this thread runs, if any; a job may not wait on its own pool, so passes nested in one run inline.
private bc.threadpool.ThreadPool* runningPool = null;

private bool canDispatch(bc.threadpool.ThreadPool* pool) {
	return pool !is null && bc.threadpool.workerCount(pool) > 1 && runningPool !is pool;
}

// Runs `step` over every element in order and ANDs the results: what a parallel pass does when it cannot run anything concurrently.
private bool andAllItems(alias step, C, T)(ref C owner, T[] items) {
	assert(items.ptr !is null || items.length == 0, "slice with length but null pointer");

	bool valid = true;
	foreach (ref item; items)
		valid &= callOver!step(owner, item);
	return valid;
}

// A slice of items dispatched as one worker job, so `dispatchItems` submits O(workers) jobs instead of O(items).
private struct SliceJob(C, T) {
	C* owner;
	bc.threadpool.ThreadPool* pool;
	T[] items;
	bool result = true;
}

private void runSlice(alias step, C, T)(void* data) @trusted {
	auto job = cast(SliceJob!(C, T)*) data;
	assert(job !is null, "null slice job");
	assert(job.owner !is null, "slice job has no owner");
	bc.threadpool.ThreadPool* previous;
	previous = runningPool;
	runningPool = job.pool;
	scope(exit) runningPool = previous;
	bool valid = true;
	foreach (ref item; job.items)
		valid &= callOver!step(*job.owner, item);
	job.result = valid;

	assert(runningPool is job.pool, "step changed active pool");
}

// `parallel!step` over `items`; the caller has marked the context as in parallel.
private bool dispatchItems(alias step, C, T)(ref C owner, bc.threadpool.ThreadPool* pool, T[] items) @trusted {
	immutable count = items.length;
	if (count <= 1 || !canDispatch(pool))
		return andAllItems!step(owner, items);

	immutable maxChunks = bc.threadpool.workerCount(pool) * 4;
	immutable chunks = count < maxChunks ? count : maxChunks;
	auto sliceJobs = fp.dynarray.create!(SliceJob!(C, T))(chunks);
	scope(exit) fp.dynarray.free(sliceJobs);
	auto jobs = fp.dynarray.create!(bc.threadpool.Job)(chunks);
	scope(exit) fp.dynarray.free(jobs);
	if (sliceJobs.isNull || jobs.isNull)
		return andAllItems!step(owner, items);

	assert(contextOf(owner).inParallel, "dispatching pass not marked parallel");
	immutable base = count / chunks;
	immutable extra = count % chunks;
	size_t offset = 0;
	foreach (i; 0 .. chunks) {
		immutable size = base + (i < extra ? 1 : 0);
		sliceJobs[i] = SliceJob!(C, T)(&owner, pool, items[offset .. offset + size]);
		jobs[i] = bc.threadpool.Job(&runSlice!(step, C, T), &sliceJobs[i]);
		offset += size;
	}
	assert(offset == count, "chunking missed items");
	if (!bc.threadpool.run(pool, jobs.slice))
		return andAllItems!step(owner, items);

	bool valid = true;
	foreach (chunk; 0 .. chunks) valid &= sliceJobs[chunk].result;
	return valid;
}

// Runs every schedule in order and ANDs the results: what `parallel` does when it cannot run anything concurrently.
private bool andAll(C, Schedules...)(ref C owner, auto ref Schedules schedules) {
	bool valid = true;
	static foreach (schedule; schedules)
		valid &= runOver(schedule, owner);
	return valid;
}

// One schedule queued onto the pool, its callable type-erased so a schedule can combine function pointers with the combinators' structs.
private struct ScheduleJob(C) {
	void* schedule;
	bool function(void* schedule, ref C owner) @nogc nothrow invoke;
	C* owner;
	bc.threadpool.ThreadPool* pool;
	bool result;
}

// wrapper: adapts a call to the function-pointer type a hook slot requires
private bool invokeSchedule(S, C)(void* schedule, ref C owner) {
	return runOver(*cast(S*) schedule, owner);
}

private void runSchedule(C)(void* argument) {
	auto job = cast(ScheduleJob!C*) argument;
	assert(job !is null, "null schedule job");
	assert(job.invoke !is null, "schedule job has no invoker");
	assert(job.owner !is null, "schedule job has no owner");
	bc.threadpool.ThreadPool* outer;
	outer = runningPool;
	runningPool = job.pool;
	scope(exit) runningPool = outer;
	job.result = job.invoke(job.schedule, *job.owner);

	assert(runningPool is job.pool, "schedule changed active pool");
}

// Generations only advance, so their sum is unchanged exactly when every one is.
private size_t watchedGeneration(const ref ecrs.context.Context context, const(ecrs.registry.ComponentId)[] watched) {
	if (watched is null) return context.generation;
	size_t sum = 0;
	foreach (id; watched) sum += context.generation(id);
	return sum;
}


version(unittest) {
	private struct Counter(int tag) { int value; }

	// Increments the entity's `C`, if it has one.
	private bool bump(C = Counter!0)(ref ecrs.context.Context context, ecrs.registry.EntityId entity) {
		if (ecrs.context.hasComponent!C(context, entity))
			++ecrs.context.getForWriting!C(context, entity).value;
		return true;
	}

	// A context with entities 1 .. count + 1, entity i holding a `C` of value i - 1.
	private ecrs.context.Context countedContext(C = Counter!0)(size_t count) {
		auto context = ecrs.context.create();
		foreach (i; 0 .. count) {
			immutable entity = ecrs.context.addEntity(context);
			assert(entity != ecrs.registry.invalidEntity, "addEntity gave a live id");
			ecrs.context.addComponent!C(context, entity).value = cast(int) i;
		}
		return context;
	}

	private int valueOf(C = Counter!0)(ref ecrs.context.Context context, size_t entity) {
		return ecrs.context.getComponent!C(context, cast(ecrs.registry.EntityId) entity).value;
	}

	private bc.threadpool.ThreadPool* makePool(size_t workers) {
		auto pool = bc.threadpool.create(workers);
		assert(pool !is null, "thread pool created");
		return pool;
	}
}

@system unittest {
	// Systems over entities, sequential and on pools of one and several workers, bound or not.
	static import fp.testing;
	auto context = countedContext(50);
	scope(exit) ecrs.context.free(context);

	assert(sequential!bump(context), "sequential schedule succeeded");
	foreach (i; 0 .. 50) assert(valueOf(context, i + 1) == i + 1, "one sequential pass bumped every entity once");

	// sequential!step stops at the first entity that fails.
	static size_t visited;
	static bool failsAtTwo(ref ecrs.context.Context, ecrs.registry.EntityId entity) @nogc nothrow {
		++visited;
		return entity != 2;
	}
	visited = 0;
	assert(!sequential!failsAtTwo(context), "sequential schedule stopped on failure");
	assert(visited == 3, "sequential stopped at entity 2, after entities 0 and 1");

	foreach (workers; [1, 4]) {
		auto pool = makePool(workers);
		scope(exit) bc.threadpool.free(pool);
		immutable before = valueOf(context, 1);
		assert(parallel!bump(context, pool), "parallel schedule succeeded");
		assert(parallel!bump(pool)(context), "parallel schedule succeeded");
		foreach (i; 0 .. 50) assert(valueOf(context, i + 1) == i + before + 2, "each parallel pass bumped every entity once");
	}

	// Bound per-entity passes compose sequentially, each finishing before the next starts.
	auto pool = makePool(4);
	scope(exit) bc.threadpool.free(pool);
	immutable before = valueOf(context, 1);
	auto runBump = parallel!bump(pool);
	assert(sequential(context, runBump, parallel!bump(pool)), "sequential schedule succeeded");
	assert(valueOf(context, 1) == before + 2, "the two composed passes each ran once");

	// Failing to allocate the jobs runs the pass inline instead.
	auto previous = fp.testing.limitAllocations(0);
	immutable passed = parallel!bump(context, pool);
	fp.testing.restoreAllocator(previous);
	assert(passed, "a pass whose jobs were refused still succeeds");
	assert(valueOf(context, 1) == before + 3, "a pass whose jobs were refused ran inline");

	// A fresh pool's job stack must grow, so failing that allocation makes the pool refuse the jobs, and the pass runs inline.
	auto fresh = makePool(4);
	scope(exit) bc.threadpool.free(fresh);
	previous = fp.testing.limitAllocations(3);
	immutable refused = parallel!bump(context, fresh);
	fp.testing.restoreAllocator(previous);
	assert(refused, "a pass the pool refused still succeeds");
	assert(valueOf(context, 1) == before + 4, "a pass the pool refused ran inline");

	// Run over an owner, a function taking it receives it, and one taking a `Context` receives its `context`.
	static import core.atomic;
	static struct Owner { ecrs.context.Context context; shared size_t visits; }
	static bool visitOwner(ref Owner owner, ecrs.registry.EntityId entity) @nogc nothrow {
		core.atomic.atomicOp!"+="(owner.visits, 1);
		return bump(owner.context, entity);
	}
	auto owner = Owner(context);
	assert(sequential!visitOwner(owner), "a sequential pass over an owner succeeded");
	assert(sequential!visitOwner()(owner), "a bound sequential pass over an owner succeeded");
	assert(sequential!bump(owner), "a sequential pass taking a Context ran over an owner");
	assert(parallel!visitOwner(owner, pool), "a parallel pass over an owner succeeded");
	assert(parallel!visitOwner(pool)(owner), "a bound parallel pass over an owner succeeded");
	assert(parallel!bump(pool)(owner), "a parallel pass taking a Context ran over an owner");
	assert(core.atomic.atomicLoad(owner.visits) == 4 * ecrs.context.entityCount(context), "the four owner passes visited every entity");
	assert(valueOf(context, 1) == before + 10, "the six owner passes bumped each entity");
}

@system unittest {
	// Slice passes: sequential stops at the first failure, parallel runs every element, on null, one- and several-worker pools, bound or not.
	static import core.atomic;
	static import fp.testing;
	static shared int runs;
	static bool bumpItem(ref ecrs.context.Context, ref int item) @nogc nothrow {
		core.atomic.atomicOp!"+="(runs, 1);
		return ++item != 3;
	}

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	int[64] items = 0;
	items[1] = 2;

	core.atomic.atomicStore(runs, 0);
	assert(!sequential!bumpItem(context, items[]), "sequential schedule stopped on failure");
	assert(core.atomic.atomicLoad(runs) == 2, "sequential ran up to the failing item");
	assert(items[0] == 1, "the item before the failure was bumped");
	assert(items[1] == 3, "the failing item was bumped");
	assert(items[2] == 0, "items after the failure were not run");
	assert(sequential!bumpItem(context, items[2 .. 4]), "sequential schedule succeeded");
	assert(sequential!bumpItem(context, items[0 .. 0]), "sequential schedule succeeded");
	assert(sequential!bumpItem(items[4 .. 6])(context), "sequential schedule succeeded");
	assert(items[2] == 1, "a sequential slice pass bumped its first item");
	assert(items[4] == 1, "a bound sequential slice pass bumped its item");
	assert(items[6] == 0, "items outside the slices were not run");

	foreach (workers; [0, 1, 4]) {
		auto pool = workers ? makePool(workers) : null;
		scope(exit) if (pool) bc.threadpool.free(pool);
		items[] = 0;
		items[7] = 2;
		core.atomic.atomicStore(runs, 0);
		assert(!parallel!bumpItem(context, pool, items[]), "parallel schedule reported failure");
		assert(core.atomic.atomicLoad(runs) == items.length, "parallel ran every item despite the failure");
		foreach (i, item; items) assert(item == (i == 7 ? 3 : 1), "each item was bumped once, the failing one from 2 to 3");
		assert(parallel!bumpItem(pool, items[8 .. $])(context), "parallel schedule succeeded");
		assert(items[8] == 2, "a bound parallel slice pass bumped its items");
		assert(items[6] == 1, "items outside the slice were not run again");
		assert(parallel!bumpItem(context, pool, items[0 .. 0]), "parallel schedule succeeded");
	}

	// Failing to allocate the jobs, or a fresh pool refusing them, runs the pass inline.
	auto fresh = makePool(4);
	scope(exit) bc.threadpool.free(fresh);
	items[] = 0;
	foreach (after; [0, 2]) {
		auto previous = fp.testing.limitAllocations(after);
		immutable passed = parallel!bumpItem(context, fresh, items[]);
		fp.testing.restoreAllocator(previous);
		assert(passed, "a slice pass whose jobs were refused still succeeds");
	}
	foreach (item; items) assert(item == 2, "both refused slice passes ran inline");

	// Run over an owner, a function taking it receives it, sequentially and on the pool, bound or not.
	static struct Tally { ecrs.context.Context context; shared int total; }
	static bool addItem(ref Tally tally, ref int item) @nogc nothrow {
		core.atomic.atomicOp!"+="(tally.total, item);
		return true;
	}
	auto tally = Tally(context);
	int[4] some = [10, 20, 30, 40];
	assert(sequential!addItem(tally, some[]), "a sequential slice pass over an owner succeeded");
	assert(sequential!addItem(some[])(tally), "a bound sequential slice pass over an owner succeeded");
	assert(parallel!addItem(tally, fresh, some[]), "a parallel slice pass over an owner succeeded");
	assert(parallel!addItem(fresh, some[])(tally), "a bound parallel slice pass over an owner succeeded");
	assert(parallel!bumpItem(fresh, some[])(tally), "a slice pass taking a Context ran over an owner");
	assert(core.atomic.atomicLoad(tally.total) == 400, "the four owner passes added every item");
	assert(some == [11, 21, 31, 41], "the Context pass bumped every item");
}

@system unittest {
	// Schedule combinators: concurrent schedules touching disjoint components, and in-order fallbacks.
	static import fp.testing;
	alias A = Counter!1, B = Counter!2, C = Counter!3;
	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	immutable entity = ecrs.context.addEntity(context);
	ecrs.context.addComponent!A(context, entity).value = 1;
	ecrs.context.addComponent!B(context, entity).value = 10;
	ecrs.context.addComponent!C(context, entity).value = 100;

	auto pool = makePool(4);
	scope(exit) bc.threadpool.free(pool);
	assert(parallel(context, pool, sequential!(bump!A)(), sequential!(bump!B)(), sequential!(bump!C)()), "the parallel combinator ran three sequential schedules");
	assert(valueOf!A(context, entity) == 2, "the first schedule bumped A");
	assert(valueOf!B(context, entity) == 11, "the second schedule bumped B");
	assert(valueOf!C(context, entity) == 101, "the third schedule bumped C");

	// With one worker the schedules run in the order given, so a later one sees what an earlier one wrote.
	static bool copyAToB(ref ecrs.context.Context context, ecrs.registry.EntityId entity) @nogc nothrow {
		if (ecrs.context.hasComponent!A(context, entity) && ecrs.context.hasComponent!B(context, entity))
			ecrs.context.getForWriting!B(context, entity).value = ecrs.context.getForWriting!A(context, entity).value;
		return true;
	}
	auto serial = makePool(1);
	scope(exit) bc.threadpool.free(serial);
	assert(parallel(context, serial, sequential!(bump!A)(), sequential!copyAToB()), "the parallel combinator ran on a one-worker pool");
	assert(valueOf!A(context, entity) == 3, "the first schedule bumped A");
	assert(valueOf!B(context, entity) == 3, "the later schedule saw the earlier one's write");

	// Fewer than two schedules skip the pool; none is vacuously true, and one failure still reports through.
	static bool fails(ref ecrs.context.Context) @nogc nothrow { return false; }
	assert(parallel(context, pool), "parallel schedule succeeded");
	assert(parallel(context, pool, sequential!(bump!A)()), "a single schedule runs without the pool");
	assert(valueOf!A(context, entity) == 4, "the single schedule bumped A");
	assert(!parallel(context, pool, &fails), "parallel schedule reported failure");

	// A pool that cannot take the jobs runs the schedules inline.
	auto fresh = makePool(4);
	scope(exit) bc.threadpool.free(fresh);
	auto previous = fp.testing.limitAllocations(0);
	immutable refused = parallel(context, fresh, sequential!(bump!A)(), sequential!(bump!A)());
	fp.testing.restoreAllocator(previous);
	assert(refused, "schedules the pool refused still succeed");
	assert(valueOf!A(context, entity) == 6, "schedules the pool refused ran inline");
}

@system unittest {
	// sequential stops at the first failure, bound or not; parallel never does, whatever the pool.
	static import core.atomic;

	// Shared, since worker threads would bump their own thread-local copies of a static.
	static shared int runs;
	static bool fails(ref ecrs.context.Context) @nogc nothrow {
		core.atomic.atomicOp!"+="(runs, 1);
		return false;
	}
	static bool succeeds(ref ecrs.context.Context) @nogc nothrow {
		core.atomic.atomicOp!"+="(runs, 1);
		return true;
	}

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);

	core.atomic.atomicStore(runs, 0);
	assert(!sequential(context, &fails, &succeeds), "sequential schedule stopped on failure");
	assert(core.atomic.atomicLoad(runs) == 1, "sequential stopped after the failing schedule");

	core.atomic.atomicStore(runs, 0);
	assert(!sequential(&fails, &succeeds)(context), "sequential schedule stopped on failure");
	assert(core.atomic.atomicLoad(runs) == 1, "a bound sequential stopped after the failing schedule");

	foreach (workers; [1, 4]) {
		auto pool = makePool(workers);
		scope(exit) bc.threadpool.free(pool);
		core.atomic.atomicStore(runs, 0);
		assert(!parallel(context, pool, &fails, &succeeds), "parallel schedule reported failure");
		assert(core.atomic.atomicLoad(runs) == 2, "parallel ran both schedules despite the failure");
		core.atomic.atomicStore(runs, 0);
		assert(!parallel(context, pool, &fails), "parallel schedule reported failure");
		assert(core.atomic.atomicLoad(runs) == 1, "parallel ran the single failing schedule once");
	}
}

@system unittest {
	// Bound schedules are copyable, and nest, combine function pointers with structs, and take a context owner.
	alias A = Counter!1, B = Counter!2;
	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	immutable entity = ecrs.context.addEntity(context);
	ecrs.context.addComponent!A(context, entity).value = 0;
	ecrs.context.addComponent!B(context, entity).value = 0;

	auto twice = sequential(sequential!(bump!A)(), sequential!(bump!A)());
	assert(twice(context), "a bound sequential schedule succeeded");
	auto copy = twice;
	assert(copy(context), "a copied bound schedule succeeded");
	assert(sequential(twice, copy)(context), "sequential schedule succeeded");
	assert(valueOf!A(context, entity) == 8, "the original, the copy and both nested each bumped A twice");

	auto pool = makePool(4);
	scope(exit) bc.threadpool.free(pool);
	auto schedule = parallel(pool, sequential!(bump!A)(), sequential(sequential!(bump!B)()));
	assert(schedule(context), "a bound parallel schedule succeeded");
	auto scheduleCopy = schedule;
	assert(sequential(schedule, scheduleCopy)(context), "sequential schedule succeeded");
	assert(valueOf!A(context, entity) == 11, "the parallel schedule and its copy bumped A");
	assert(valueOf!B(context, entity) == 3, "the nested sequential bumped B in both runs");

	assert(parallel(pool, parallel!(bump!A)(pool), parallel!(bump!B)(pool))(context), "parallel schedule succeeded");
	assert(valueOf!A(context, entity) == 12, "the nested parallel pass bumped A");
	assert(valueOf!B(context, entity) == 4, "the nested parallel pass bumped B");

	static struct Wrapper {
		ecrs.context.Context context;
		int payload;
	}
	auto wrapper = Wrapper(context, 7);
	assert(twice(wrapper), "a bound schedule runs over an owner");
	assert(schedule(wrapper), "a bound parallel schedule runs over an owner");
	assert(parallel!(bump!A)(pool)(wrapper), "parallel schedule succeeded");
	assert(valueOf!A(context, entity) == 16, "the owner runs bumped A four times");

	// Schedules and systems taking the owner receive it however deeply nested; `ticks` is atomic since two threads tick at once.
	static import core.atomic;
	static struct Game { ecrs.context.Context context; shared int ticks; }
	static bool tick(ref Game game) @nogc nothrow {
		core.atomic.atomicOp!"+="(game.ticks, 1);
		return true;
	}
	static bool tickPer(ref Game game, ecrs.registry.EntityId) @nogc nothrow {
		core.atomic.atomicOp!"+="(game.ticks, 1);
		return true;
	}
	auto game = Game(context);
	assert(sequential(game, &tick, sequential(&tick, sequential!tickPer(), sequential!(bump!A)()), parallel(pool, &tick)), "sequential schedule succeeded");
	assert(core.atomic.atomicLoad(game.ticks) == 3 + ecrs.context.entityCount(context), "every owner schedule ticked, the per-entity one once per entity");
	assert(valueOf!A(context, entity) == 17, "the nested system taking a Context bumped A");
	assert(parallel(game, pool, &tick, &tick), "parallel schedules over an owner succeeded");
	assert(sequential(&tick, twice)(game), "an owner schedule beside Context schedules succeeded");
	assert(core.atomic.atomicLoad(game.ticks) == 6 + ecrs.context.entityCount(context), "three more owner ticks");
	assert(valueOf!A(context, entity) == 19, "the Context schedule ran over the owner");
}

@system unittest {
	// untilStable reruns until the watched components, or all of them, hold still, and stops at a failure; bound, it nests in other schedules.
	alias A = Counter!1, B = Counter!2;
	static bool raiseAToFive(ref ecrs.context.Context context, ecrs.registry.EntityId entity) @nogc nothrow {
		if (ecrs.context.hasComponent!A(context, entity) && ecrs.context.getComponent!A(cast(const) context, entity).value < 5)
			++ecrs.context.getForWriting!A(context, entity).value;
		return true;
	}
	static size_t calls;
	static bool counted(ref ecrs.context.Context context) @nogc nothrow {
		++calls;
		return sequential!raiseAToFive(context);
	}
	static bool touchB(ref ecrs.context.Context context) @nogc nothrow {
		++calls;
		++ecrs.context.getForWriting!B(context, 1).value;
		return true;
	}
	static bool fails(ref ecrs.context.Context) @nogc nothrow {
		++calls;
		return false;
	}

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	immutable entity = ecrs.context.addEntity(context);
	assert(entity == 1, "the first entity is 1");
	ecrs.context.addComponent!A(context, entity).value = 0;
	ecrs.context.addComponent!B(context, entity).value = 0;

	calls = 0;
	assert(untilStable(context, &counted), "untilStable reached fixed point");
	assert(valueOf!A(context, entity) == 5, "untilStable raised A to its fixed point");
	assert(calls == 6, "untilStable ran once more than the changes");

	// Watching A alone, a schedule that only touches B settles after one run; watching everything, it never would.
	immutable ecrs.registry.ComponentId[1] watchA = [ecrs.registry.componentId!A()];
	calls = 0;
	assert(untilStable(context, &touchB, watchA[]), "untilStable reached fixed point");
	assert(calls == 1, "a schedule changing only unwatched components settles after one run");

	calls = 0;
	assert(!untilStable(context, &fails), "untilStable stopped on failure");
	assert(calls == 1, "untilStable stops at the first failure");

	ecrs.context.getForWriting!A(context, entity).value = 2;
	auto pool = makePool(4);
	scope(exit) bc.threadpool.free(pool);
	auto settle = untilStable(parallel!raiseAToFive(pool), null);
	settle.watched = watchA[];
	auto copy = settle;
	assert(sequential(copy, &touchB)(context), "sequential schedule succeeded");
	assert(valueOf!A(context, entity) == 5, "the copied untilStable raised A to its fixed point");

	static struct Wrapper { ecrs.context.Context context; size_t runs; }
	auto wrapper = Wrapper(context);
	assert(untilStable(&counted)(wrapper), "untilStable reached fixed point");
	static bool run(ref Wrapper wrapped) @nogc nothrow {
		++wrapped.runs;
		return true;
	}
	assert(untilStable(wrapper, &run), "untilStable over an owner succeeded");
	assert(untilStable(&run)(wrapper), "a bound untilStable over an owner succeeded");
	assert(wrapper.runs == 2, "a schedule changing nothing settles after one run");
}

@system unittest {
	// whenChanged reruns on a watched change, absorbs its own writes, retries after failing, and keeps its state when nested.
	alias A = Counter!1, B = Counter!2;
	static size_t calls;
	static bool fail;
	static bool bumpA(ref ecrs.context.Context context) @nogc nothrow {
		++calls;
		++ecrs.context.getForWriting!A(context, 1).value;
		return !fail;
	}

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	assert(ecrs.context.addEntity(context) == 1, "the first entity is 1");
	ecrs.context.addComponent!A(context, 1).value = 0;
	ecrs.context.addComponent!B(context, 1).value = 0;
	immutable ecrs.registry.ComponentId[1] watchB = [ecrs.registry.componentId!B()];

	calls = 0;
	size_t seen = neverRan;
	assert(whenChanged(context, &bumpA, seen, watchB[]), "the first whenChanged succeeded");
	assert(calls == 1, "whenChanged runs the first time");
	assert(whenChanged(context, &bumpA, seen, watchB[]), "an unchanged whenChanged succeeds");
	assert(calls == 1, "whenChanged skips when B is unchanged");
	++ecrs.context.getForWriting!B(context, 1).value;
	assert(whenChanged(context, &bumpA, seen, watchB[]), "whenChanged after a change succeeded");
	assert(calls == 2, "whenChanged reruns after B changed");

	// Watching everything, its own write to A is absorbed, but a later one is not.
	seen = neverRan;
	assert(whenChanged(context, &bumpA, seen), "first run executes");
	assert(whenChanged(context, &bumpA, seen), "second run skips unchanged store");
	assert(calls == 3, "only first run bumped A");
	++ecrs.context.getForWriting!A(context, 1).value;
	assert(whenChanged(context, &bumpA, seen), "whenChanged after an outside write succeeded");
	assert(calls == 4, "a write to A after its run is not absorbed");

	fail = true;
	++ecrs.context.getForWriting!B(context, 1).value;
	immutable kept = seen;
	assert(!whenChanged(context, &bumpA, seen, watchB[]), "whenChanged reports the schedule's failure");
	assert(seen == kept, "a failed run keeps the last generation seen");
	assert(calls == 5, "the failing schedule ran once");
	fail = false;
	assert(whenChanged(context, &bumpA, seen, watchB[]), "whenChanged retries after a failure");
	assert(calls == 6, "the retry ran the schedule");

	// Nested, it remembers its last run, and a copy keeps its own.
	auto schedule = sequential(whenChanged(&bumpA, watchB[]), untilStable(whenChanged(&bumpA, watchB[])));
	assert(schedule(context), "the nested whenChanged schedules succeeded");
	assert(calls == 8, "both nested whenChanged ran the first time");
	assert(schedule(context), "the unchanged nested schedules succeeded");
	assert(calls == 8, "nested whenChanged remember their last run");
	auto copy = schedule;
	++ecrs.context.getForWriting!B(context, 1).value;
	assert(copy(context), "the copied schedule succeeded");
	assert(calls == 10, "the copy reran after B changed");
	assert(schedule(context), "the original schedule succeeded");
	assert(calls == 12, "the original keeps its own state and reran");
	assert(parallel(context, null, schedule, copy), "both schedules ran inline");
	assert(calls == 12, "neither reran with B unchanged");

	static struct Wrapper { ecrs.context.Context context; size_t runs; }
	auto wrapper = Wrapper(context);
	auto onChange = whenChanged(&bumpA, watchB[]);
	assert(onChange(wrapper), "first wrapper run executes");
	assert(onChange(wrapper), "second wrapper run skips");
	assert(calls == 13, "only first wrapper run bumped A");
	static bool run(ref Wrapper wrapped) @nogc nothrow {
		++wrapped.runs;
		return true;
	}
	seen = neverRan;
	auto onOwnerChange = whenChanged(&run, watchB[]);
	assert(whenChanged(wrapper, &run, seen, watchB[]), "first owner run executes");
	assert(whenChanged(wrapper, &run, seen, watchB[]), "second owner run skips");
	assert(onOwnerChange(wrapper), "first bound owner run executes");
	assert(onOwnerChange(wrapper), "second bound owner run skips");
	assert(wrapper.runs == 2, "owner ran twice across both schedules");
}

@system unittest {
	// Both parallel combinators mark the context while they run, even inline, so structural changes inside fail an assert.
	static import core.atomic;
	static shared int sawParallel;

	static bool observe(ref ecrs.context.Context context, ecrs.registry.EntityId) @nogc nothrow {
		if (ecrs.context.inParallel(context)) core.atomic.atomicOp!"+="(sawParallel, 1);
		return true;
	}
	static bool observeWhole(ref ecrs.context.Context context) @nogc nothrow {
		if (ecrs.context.inParallel(context)) core.atomic.atomicOp!"+="(sawParallel, 1);
		return true;
	}

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);
	foreach (i; 0 .. 4) assert(ecrs.context.addEntity(context) != ecrs.registry.invalidEntity, "new entity allocation succeeded");

	foreach (workers; [1, 4]) {
		auto pool = makePool(workers);
		scope(exit) bc.threadpool.free(pool);

		core.atomic.atomicStore(sawParallel, 0);
		assert(parallel!observe(context, pool), "parallel schedule succeeded");
		assert(sawParallel == ecrs.context.entityCount(context), "the parallel pass saw the parallel mark on every entity");
		assert(!ecrs.context.inParallel(context), "context is no longer in parallel section");

		core.atomic.atomicStore(sawParallel, 0);
		assert(parallel(context, pool, &observeWhole), "parallel schedule succeeded");
		assert(parallel(context, pool, &observeWhole, &observeWhole), "parallel schedule succeeded");
		assert(sawParallel == 3, "both parallel combinators marked the context");
		assert(!ecrs.context.inParallel(context), "context is no longer in parallel section");
	}

	assert(sequential!observe(context), "sequential schedule succeeded");
	assert(!ecrs.context.inParallel(context), "context is no longer in parallel section");

	// Slice passes mark the context too; inside concurrentWrites their jobs may add components to entities they own, and the phase closes even on failure.
	alias Mark = Counter!4, Other = Counter!5;
	static bool observeItem(C)(ref ecrs.context.Context context, ref ecrs.registry.EntityId entity) @nogc nothrow {
		if (ecrs.context.inParallel(context)) core.atomic.atomicOp!"+="(sawParallel, 1);
		return ecrs.context.addComponent!C(context, entity) !is null;
	}
	ecrs.registry.EntityId[4] owned = [1, 2, 3, 4];
	auto pool = makePool(4);
	scope(exit) bc.threadpool.free(pool);
	core.atomic.atomicStore(sawParallel, 0);
	assert(ecrs.context.reserveConcurrentAdds!Mark(context, owned.length), "reserved slots for concurrent additions");
	assert(concurrentWrites(context, parallel!(observeItem!Mark)(pool, owned[])), "parallel schedule succeeded");
	assert(sawParallel == owned.length, "every job saw the parallel mark");
	assert(!ecrs.context.inParallel(context), "the context is no longer in a parallel section");
	foreach (ownedEntity; owned) assert(ecrs.context.hasComponent!Mark(context, ownedEntity), "entity has component");

	assert(ecrs.context.reserveConcurrentAdds!Other(context, owned.length), "reserved slots for concurrent additions");
	assert(sequential(concurrentWrites(parallel!(observeItem!Other)(pool, owned[])))(context), "sequential schedule succeeded");
	foreach (ownedEntity; owned) assert(ecrs.context.hasComponent!Other(context, ownedEntity), "entity has component");

	static bool fails(ref ecrs.context.Context) @nogc nothrow { return false; }
	assert(!concurrentWrites(context, &fails), "concurrentWrites propagated failure");
	assert(ecrs.context.addEntity(context) != ecrs.registry.invalidEntity, "new entity allocation succeeded"); // a structural change, so the phase is closed

	// Over an owner, which holds the context itself so structural changes reach it, the jobs receive the owner.
	alias Owned = Counter!6;
	static struct Owner { ecrs.context.Context context; shared size_t adds; }
	static bool addOwned(ref Owner owner, ref ecrs.registry.EntityId entity) @nogc nothrow {
		core.atomic.atomicOp!"+="(owner.adds, 1);
		return ecrs.context.addComponent!Owned(owner.context, entity) !is null;
	}
	Owner owner;
	owner.context = ecrs.context.create();
	scope(exit) ecrs.context.free(owner.context);
	foreach (i; 0 .. owned.length) assert(ecrs.context.addEntity(owner.context) != ecrs.registry.invalidEntity, "new entity allocation succeeded");
	assert(ecrs.context.reserveConcurrentAdds!Owned(owner.context, owned.length), "reserved slots for concurrent additions");
	assert(concurrentWrites(parallel!addOwned(pool, owned[]))(owner), "parallel schedule succeeded");
	assert(owner.adds == owned.length, "every owner job ran");
	assert(!ecrs.context.inParallel(owner.context), "the owner's context is no longer in a parallel section");
	foreach (ownedEntity; owned) assert(ecrs.context.hasComponent!Owned(owner.context, ownedEntity), "entity has component");

	// An owner may hold its context by pointer, and a job holding the store to itself may change its structure inside a parallel pass.
	static struct Engine { ecrs.context.Context* store; alias context = store; }
	static bool spawn(ref Engine engine, ref ecrs.registry.EntityId entity) @nogc nothrow {
		ecrs.context.beginExclusive(*engine.store);
		scope(exit) ecrs.context.endExclusive(*engine.store);
		entity = ecrs.context.addEntity(*engine.store);
		return entity != ecrs.registry.invalidEntity && ecrs.context.addComponent!Owned(*engine.store, entity) !is null;
	}
	auto engine = Engine(&owner.context);
	ecrs.registry.EntityId[1] spawned;
	assert(parallel!spawn(engine, pool, spawned[]), "an exclusive job added an entity inside a parallel pass");
	assert(ecrs.context.hasComponent!Owned(owner.context, spawned[0]), "the spawned entity holds its component");
	assert(sequential(engine, parallel!spawn(null, spawned[])), "an exclusive job ran inline inside a sequential schedule");
	assert(!ecrs.context.inExclusive(owner.context), "the context is no longer in an exclusive section");
}
