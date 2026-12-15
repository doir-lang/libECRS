/// End-to-end tests for `ecrs.query`: re-validation, early cutoff, provenance, compaction, cycles, fallbacks, report replay hooks, host wrappers, refusal recovery, parallel batches, and incremental schedules.
module ecrs.query.tests;

version (unittest):

static import bc.spinlock;
static import bc.threadpool;
static import core.atomic;
static import ecrs.context;
static import ecrs.query;
static import ecrs.registry;
static import ecrs.relation;
static import ecrs.schedules;
static import fp.dynarray;
static import fp.string;
static import fp.string.numbers;
static import fp.testing;


@nogc nothrow:

// --- tests -------------------------------------------------------------------

private {
	struct TestLog {
		fp.dynarray.DynamicArray!(fp.string.String) entries;
	}

	void clearLog(ref TestLog log) @nogc nothrow {
		fp.dynarray.clear(log.entries);
	}

	void freeLog(ref TestLog log) @nogc nothrow {
		fp.dynarray.free(log.entries);
	}

	fp.string.String joinLog(ref TestLog log) @nogc nothrow {
		fp.string.String joined;
		foreach (ref entry; fp.dynarray.slice(log.entries)) {
			assert(fp.string.concatenate(joined, fp.string.slice(entry)), "log join appends entry");
			assert(fp.string.concatenate(joined, "\n"), "log join appends newline");
		}
		return joined;
	}

	struct TestReports {
		fp.dynarray.DynamicArray!(fp.string.String) items;

		void finalize() @nogc nothrow {
			fp.dynarray.free(items);
		}
	}

	struct TestHost {
		ecrs.query.QueryEngine base = ecrs.query.withReportHooks(&testReportHooks);
		alias base this;
		TestLog* log = null;
		bc.spinlock.SpinLock logLock;
	}

	static assert(ecrs.query.isQueryEngine!TestHost, "TestHost embeds QueryEngine at offset 0");

	TestHost createHost(ref ecrs.context.Context store, TestLog* log = null) @nogc nothrow {
		TestHost host;
		ecrs.query.initialize(host.base, store, &testReportHooks);
		host.log = log;
		return host;
	}

	bool appendLogLine(ref TestHost host, const(char)[] text) @nogc nothrow {
		if (host.log is null) return true;
		auto owned = fp.string.clone(text);
		if (owned.isNull) {
			ecrs.query.fail(host.base);
			return false;
		}
		bc.spinlock.lockForWriting(host.logLock);
		immutable pushed = fp.dynarray.pushBack(host.log.entries, owned.get);
		bc.spinlock.unlockForWriting(host.logLock);
		if (pushed) return true;
		ecrs.query.fail(host.base);
		return false;
	}

	bool emitReport(ref TestHost host, const(char)[] text) @nogc nothrow {
		if (ecrs.query.runsNoQuery(host.base)) return appendLogLine(host, text);
		immutable owner = ecrs.query.currentQuery(host.base);
		auto owned = fp.string.clone(text);
		if (owned.isNull) {
			ecrs.query.fail(host.base);
			return false;
		}
		auto reports = &ecrs.context.getForWriting!TestReports(*host.store, owner);
		if (!fp.dynarray.pushBack(reports.items, owned.get)) {
			ecrs.query.fail(host.base);
			return false;
		}
		return true;
	}

	bool attachTestReports(ref ecrs.context.Context store, ecrs.registry.EntityId queryEntity) @nogc nothrow {
		return ecrs.context.addComponent!TestReports(store, queryEntity) !is null;
	}

	bool hasTestReports(ref const ecrs.context.Context store, ecrs.registry.EntityId queryEntity) @nogc nothrow {
		return fp.dynarray.size(ecrs.context.getComponent!TestReports(store, queryEntity).items) != 0;
	}

	void clearTestReports(ref ecrs.query.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow {
		auto reports = &ecrs.context.getForWriting!TestReports(*engine.store, queryEntity);
		fp.dynarray.clear(reports.items);
	}

	void emitTestReports(ref ecrs.query.QueryEngine engine, ecrs.registry.EntityId queryEntity) @nogc nothrow {
		auto host = &ecrs.query.hostEngine!TestHost(engine);
		if (host.log is null) return;
		auto reports = ecrs.context.getComponent!TestReports(*engine.store, queryEntity);
		foreach (ref item; fp.dynarray.slice(reports.items)) {
			if (!appendLogLine(*host, fp.string.slice(item))) return;
		}
	}

	bool recordTestEngineError(ref ecrs.query.QueryEngine engine, ecrs.query.EngineErrorKind kind, const(char)[] detail) @nogc nothrow {
		auto host = &ecrs.query.hostEngine!TestHost(engine);
		fp.string.String text;
		scope(exit) fp.string.free(text);
		bool built = false;
		final switch (kind) {
			case ecrs.query.EngineErrorKind.cycle:
				built = fp.string.concatenate(text, "cycle: ") && fp.string.concatenate(text, detail);
				break;
			case ecrs.query.EngineErrorKind.runningEffect:
				built = fp.string.concatenate(text, "effect: ") && fp.string.concatenate(text, detail);
				break;
			case ecrs.query.EngineErrorKind.depthLimit:
				built = fp.string.concatenate(text, "depth(")
					&& fp.string.numbers.appendUnsigned(text, engine.depthLimit)
					&& fp.string.concatenate(text, "): ")
					&& fp.string.concatenate(text, detail);
				break;
		}
		if (!built) return false;
		return emitReport(*host, fp.string.slice(text));
	}

	immutable ecrs.query.ReportHooks testReportHooks = ecrs.query.ReportHooks(
		&attachTestReports,
		&hasTestReports,
		&clearTestReports,
		&emitTestReports,
		&recordTestEngineError,
	);

	ecrs.registry.EntityId addEntityChecked(ref ecrs.context.Context store) @nogc nothrow {
		immutable entity = ecrs.context.addEntity(store);
		assert(entity != ecrs.registry.invalidEntity, "test store entity creation succeeded");
		return entity;
	}

	T* addComponentChecked(T)(ref ecrs.context.Context store, ecrs.registry.EntityId entity) @nogc nothrow {
		auto component = ecrs.context.addComponent!T(store, entity);
		assert(component !is null, "test store component addition succeeded");
		return component;
	}

	struct Amount {
		int value;
	}

	shared int runs;

	struct Input {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref TestHost host, Key key) @nogc nothrow {
			core.atomic.atomicOp!"+="(runs, 1);
			if (!ecrs.query.read(host.base, key.related[0])) return 0;
			return ecrs.context.getComponent!Amount(*host.store, key.related[0]).value;
		}
	}

	struct IsPositive {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static bool compute(ref TestHost host, Key key) @nogc nothrow {
			core.atomic.atomicOp!"+="(runs, 1);
			auto amount = ecrs.query.query!Input(host, key);
			if (amount is null) return false;
			if (*amount < 0 && !emitReport(host, "negative")) return false;
			return *amount > 0;
		}
	}

	struct Sign {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref TestHost host, Key key) @nogc nothrow {
			core.atomic.atomicOp!"+="(runs, 1);
			auto positive = ecrs.query.query!IsPositive(host, key);
			return positive is null ? 0 : (*positive ? 1 : -1);
		}
	}

	struct Parity {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref TestHost host, Key key) @nogc nothrow {
			if (!ecrs.query.read(host.base, key.related[0])) return 0;
			if (ecrs.context.getComponent!Amount(*host.store, key.related[0]).value & 1)
				cast(void) emitReport(host, "odd");
			return 0;
		}
	}

	struct Wrap {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref TestHost host, Key key) @nogc nothrow {
			auto value = ecrs.query.query!Parity(host, key);
			return value is null ? 0 : *value;
		}
	}

	struct Twin {
		alias Key = int;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref TestHost host, int key) @nogc nothrow {
			core.atomic.atomicOp!"+="(runs, 1);
			immutable entity = ecrs.query.createEntity(host.base, ecrs.registry.invalidEntity);
			if (entity == ecrs.registry.invalidEntity) return Value([ecrs.registry.invalidEntity]);
			auto amount = ecrs.query.produce!Amount(host.base, entity);
			if (amount is null) return Value([ecrs.registry.invalidEntity]);
			amount.value = key;
			return Value([entity]);
		}
	}

	struct Copy {
		alias Key = ecrs.relation.Relation!1;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref TestHost host, Key key) @nogc nothrow {
			immutable knob = key.related[0];
			assert(ecrs.query.read(host.base, knob), "Copy read knob");
			immutable entity = ecrs.query.createEntity(host.base, knob);
			auto amount = ecrs.query.produce!Amount(host.base, entity);
			assert(entity != ecrs.registry.invalidEntity, "Copy created valid entity");
			assert(amount !is null, "Copy produced Amount");
			amount.value = ecrs.context.getComponent!Amount(*host.store, knob).value;
			return Value([entity]);
		}
	}

	struct Stamp {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static void strip(ref ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow {
			cast(void) component;
			cast(void) owner;
			assert(ecrs.context.removeComponent!Amount(store, entity), "Stamp stripped Amount");
		}
		static size_t hash(ref const ecrs.context.Context store, ecrs.registry.EntityId entity, size_t component, ecrs.registry.EntityId owner) @nogc nothrow {
			cast(void) store;
			cast(void) entity;
			cast(void) component;
			cast(void) owner;
			return 0;
		}
		static bool compute(ref TestHost host, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			addComponentChecked!Amount(*host.store, entity).value = 9;
			auto output = ecrs.query.Output(ecrs.registry.componentId!Amount(), &strip, &hash, [entity]);
			assert(ecrs.query.recordOutput(host.base, output, ecrs.query.OutputUniqueness.shared_), "first shared output recorded");
			assert(ecrs.query.recordOutput(host.base, output, ecrs.query.OutputUniqueness.shared_), "duplicate shared output ignored");
			return true;
		}
	}

	struct CopiedAmount {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref TestHost host, Key key) @nogc nothrow {
			immutable knob = key.related[0];
			core.atomic.atomicOp!"+="(runs, 1);
			auto copy = ecrs.query.query!Copy(host, Copy.Key([knob]));
			return copy is null ? 0 : ecrs.context.getComponent!Amount(*host.store, copy.related[0]).value;
		}
	}

	__gshared int liveOwned;

	struct Owned {
		fp.dynarray.DynamicArray!int items;
		void finalize() @nogc nothrow {
			if (items.isNull) return;
			--liveOwned;
			fp.dynarray.free(items);
		}
	}

	struct Listing {
		alias Key = ecrs.relation.Relation!1;
		alias Value = Owned;
		static Owned compute(ref TestHost host, Key key) @nogc nothrow {
			immutable knob = key.related[0];
			assert(ecrs.query.read(host.base, knob), "Listing read knob");
			Owned value;
			immutable pushed = fp.dynarray.pushBack(value.items, ecrs.context.getComponent!Amount(*host.store, knob).value);
			assert(pushed, "Listing pushed value");
			++liveOwned;
			return value;
		}
		static bool valueEqual(ref const Owned first, ref const Owned second) @nogc nothrow {
			return fp.dynarray.slice(first.items) == fp.dynarray.slice(second.items);
		}
	}

	struct Resolve {
		alias Key = long;
		alias Value = long;
		static long compute(ref TestHost host, long key) @nogc nothrow {
			if (key == 0) return 0;
			if (key == -1) {
				auto back = ecrs.query.query!Resolve(host, -3);
				return back is null ? -1 : *back;
			}
			auto next = ecrs.query.query!Resolve(host, key > 0 ? key - 1 : key + 1);
			return next is null ? -1 : *next;
		}
	}

	struct Unsigned {
		alias Key = uint;
		alias Value = bool;
		static bool compute(ref TestHost host, uint key) @nogc nothrow {
			return ecrs.query.query!Unsigned(host, key) is null;
		}
	}

	struct Spawn {
		alias Key = int;
		alias Value = ecrs.relation.Relation!1;
		static Value compute(ref TestHost host, int key) @nogc nothrow {
			immutable entity = ecrs.query.createEntity(host.base, ecrs.registry.invalidEntity);
			fp.dynarray.DynamicArray!int list;
			scope(exit) fp.dynarray.free(list);
			if (entity != ecrs.registry.invalidEntity && !fp.dynarray.pushBack(list, key)) ecrs.query.fail(host.base);
			return Value([entity]);
		}
	}

	struct Depth {
		alias Key = size_t;
		alias Value = size_t;
		static size_t compute(ref TestHost host, size_t key) @nogc nothrow {
			assert(ecrs.context.getComponent!(ecrs.query.Claim)(*host.store, ecrs.query.currentQuery(host.base)).frame == key, "claim frame matches nesting depth");
			return key == 3 ? key : *ecrs.query.query!Depth(host, key + 1);
		}
	}

	struct Spin {
		alias Key = uint;
		alias Value = uint;
		static uint compute(ref TestHost host, uint key) @nogc nothrow {
			auto self = ecrs.query.query!Spin(host, key);
			return self is null ? 0 : *self;
		}
	}

	struct Node {
		mixin ecrs.relation.Relates!2;
		int label;
		size_t count;
	}

	struct Pair {
		mixin ecrs.relation.Relates!("first", "second");
	}

	shared int equalRuns;

	struct Equal {
		alias Key = Pair;
		alias Value = bool;
		static bool cycleFallback(ref TestHost host, Pair key) @nogc nothrow {
			cast(void) host;
			cast(void) key;
			return true;
		}
		static bool compute(ref TestHost host, Pair key) @nogc nothrow {
			core.atomic.atomicOp!"+="(equalRuns, 1);
			if (!ecrs.query.read(host.base, key.first) || !ecrs.query.read(host.base, key.second)) return false;
			auto left = ecrs.context.getComponent!Node(*host.store, key.first);
			auto right = ecrs.context.getComponent!Node(*host.store, key.second);
			if (left.label != right.label || left.count != right.count) return false;
			foreach (i; 0 .. left.count) {
				auto same = ecrs.query.query!Equal(host, Pair([left.related[i], right.related[i]]));
				if (same is null || !*same) return false;
			}
			return true;
		}
	}

	shared int sharedRuns;

	struct Shared {
		alias Key = int;
		alias Value = int;
		static int compute(ref TestHost host, int key) @nogc nothrow {
			cast(void) key;
			core.atomic.atomicOp!"+="(sharedRuns, 1);
			if (!emitReport(host, "shared")) return 0;
			return 100;
		}
	}

	struct Fan {
		alias Key = int;
		alias Value = int;
		static int compute(ref TestHost host, int key) @nogc nothrow {
			auto baseValue = ecrs.query.query!Shared(host, 0);
			if (baseValue is null) return 0;
			if (key % 3 == 0) {
				auto text = fp.string.joined("fan ", key);
				if (text.isNull) {
					ecrs.query.fail(host.base);
					return 0;
				}
				scope(exit) fp.string.free(text.get);
				if (!emitReport(host, fp.string.slice(text.get))) return 0;
			}
			return *baseValue + key;
		}
	}

	struct Ring {
		alias Key = int;
		alias Value = int;
		static int compute(ref TestHost host, int key) @nogc nothrow {
			auto next = ecrs.query.query!Ring(host, (key + 1) % 4);
			return next is null ? key : *next;
		}
	}

	__gshared const(ecrs.registry.EntityId)[] wideInputs;
	enum size_t wideReads = 80;
	shared int wideRuns;

	struct Wide {
		alias Key = int;
		alias Value = int;
		static int compute(ref TestHost host, int key) @nogc nothrow {
			core.atomic.atomicOp!"+="(wideRuns, 1);
			int sum = 0;
			foreach (entity; wideInputs[key * wideReads .. (key + 1) * wideReads]) {
				if (!ecrs.query.read(host.base, entity)) return 0;
				sum += ecrs.context.getComponent!Amount(*host.store, entity).value;
			}
			return sum;
		}
	}

	struct ClaimOutput {
		alias Key = ecrs.relation.Relation!1;
		alias Value = bool;
		static bool compute(ref TestHost host, Key key) @nogc nothrow {
			immutable entity = key.related[0];
			auto output = ecrs.query.Output(ecrs.registry.componentId!Amount(), &Stamp.strip, &Stamp.hash, [entity]);
			if (!ecrs.query.recordOutput(host.base, output, ecrs.query.OutputUniqueness.unique)) return false;
			ecrs.query.beginExclusive(host.base);
			addComponentChecked!Amount(*host.store, entity).value = 9;
			ecrs.query.endExclusive(host.base);
			return true;
		}
	}

	struct Refuse {
		alias Key = int;
		alias Value = int;
		static int compute(ref TestHost host, int key) @nogc nothrow {
			if (key == 5) ecrs.query.fail(host.base);
			return key;
		}
	}

	version (WebAssembly)
		enum int chainTop = 23;
	else
		enum int chainTop = 63;

	struct Chain {
		alias Key = int;
		alias Value = int;
		static int compute(ref TestHost host, int key) @nogc nothrow {
			shared int spin = 0;
			foreach (i; 0 .. 2000) core.atomic.atomicOp!"+="(spin, 1);
			spin = spin;
			if (key == chainTop) return 0;
			auto next = ecrs.query.query!Chain(host, key + 1);
			return next is null ? -1 : *next + 1;
		}
	}

	struct PlainLoop {
		alias Key = int;
		alias Value = int;
		static int compute(ref ecrs.query.QueryEngine engine, int key) @nogc nothrow {
			auto self = ecrs.query.query!PlainLoop(engine, key);
			return self is null ? -1 : *self;
		}
	}

	struct PlainDeep {
		alias Key = int;
		alias Value = int;
		static int compute(ref ecrs.query.QueryEngine engine, int key) @nogc nothrow {
			if (key == 0) return 0;
			auto next = ecrs.query.query!PlainDeep(engine, key - 1);
			return next is null ? -1 : *next;
		}
	}

	struct Gauge {
		int value;
	}

	struct Polarity {
		alias Key = ecrs.relation.Relation!1;
		alias Value = int;
		static int compute(ref TestHost host, Key key) @nogc nothrow {
			if (!ecrs.query.read(host.base, key.related[0])) return 0;
			immutable value = ecrs.context.getComponent!Gauge(*host.store, key.related[0]).value;
			return value < 0 ? -1 : value > 0;
		}
	}

	struct Level {
		int value;
	}

	struct Watch {
		mixin ecrs.relation.Relates!"other";
	}

	shared size_t levelRuns;

	struct Levels {
		alias Tag = Level;
		alias Order = long;
		static long orderOf(ref TestHost host, ecrs.registry.EntityId entity) @nogc nothrow {
			cast(void) host;
			return -cast(long) entity;
		}
		static int compare(ref TestHost host, ref const long first, ref const long second) @nogc nothrow {
			cast(void) host;
			return first < second ? -1 : first > second;
		}
		static bool run(ref TestHost host, ecrs.registry.EntityId entity) @nogc nothrow {
			core.atomic.atomicOp!"+="(levelRuns, 1);
			long value = ecrs.context.getComponent!Level(*host.store, entity).value;
			if (auto watched = ecrs.context.findComponent!Watch(*host.store, entity)) {
				const sign = ecrs.query.query!Polarity(host, Polarity.Key([watched.other]));
				if (sign is null) return false;
				value += *sign;
			}
			if (value >= 0) return true;
			auto message = fp.string.joined("negative ", value);
			if (message.isNull) {
				ecrs.query.fail(host.base);
				return false;
			}
			scope(exit) fp.string.free(message.get);
			return emitReport(host, fp.string.slice(message.get)) && false;
		}
	}

	size_t stepRuns;
	bool stepSucceeds = true;
	bool scheduleStep(ref TestHost host) @nogc nothrow {
		cast(void) host;
		++stepRuns;
		return stepSucceeds;
	}
}


@system unittest {
	// Plain QueryEngine without reportHooks handles cycles and depth limits cleanly.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto engine = ecrs.query.create(store);
	scope(exit) ecrs.query.free(engine);
	assert(*ecrs.query.query!PlainLoop(engine, 1) == -1, "plain engine handles cycle without hooks");
	engine.depthLimit = 8;
	assert(*ecrs.query.query!PlainDeep(engine, 16) == -1, "plain engine handles depth limit without hooks");
}

@system unittest {
	// Re-validation, early cutoff, replayed reports, revalidateStale, and markReadersStale.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	TestLog log;
	scope(exit) freeLog(log);
	auto host = createHost(store, &log);
	scope(exit) ecrs.query.free(host.base);

	immutable entity = addEntityChecked(store);
	addComponentChecked!Amount(store, entity).value = 3;
	assert(ecrs.query.markChanged(host.base, entity), "markChanged succeeds for entity");

	runs = 0;
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "initial Sign is 1");
	assert(runs == 3, "initial demand ran all three queries");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "repeated Sign hits cache");
	assert(runs == 3, "cached demand ran nothing");

	ecrs.query.beginRevision(host.base);
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "unchanged revision reuses memo");
	assert(runs == 3, "unchanged revision ran nothing");

	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, entity).value = 3;
	assert(ecrs.query.markChanged(host.base, entity), "markChanged records unchanged rewrite");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "equal Input cuts off downstream");
	assert(runs == 4, "only Input re-ran on equal rewrite");

	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, entity).value = 5;
	assert(ecrs.query.markChanged(host.base, entity), "markChanged records positive update");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "equal IsPositive cuts off Sign");
	assert(runs == 6, "Input and IsPositive re-ran while Sign cut off");
	assert(fp.dynarray.size(log.entries) == 0, "positive values produced no reports");

	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, entity).value = -1;
	assert(ecrs.query.markChanged(host.base, entity), "markChanged records sign flip");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == -1, "flipped input updates Sign");
	assert(runs == 9, "all three queries re-ran on sign flip");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == -1, "second demand in revision does not duplicate report");
	assert(fp.dynarray.size(log.entries) == 1, "warning emitted once per revision");

	ecrs.query.beginRevision(host.base);
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == -1, "reused memo replays report in new revision");
	assert(runs == 9, "reused memo ran nothing");
	assert(fp.dynarray.size(log.entries) == 2, "reused memo emitted second report");
	assert(fp.string.slice(log.entries[1]) == "negative", "replayed report text matches");

	assert(emitReport(host, "direct"), "direct report outside query succeeds");
	assert(fp.dynarray.size(log.entries) == 3, "direct report appended immediately");
	assert(fp.string.slice(log.entries[2]) == "direct", "direct report text matches");

	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, entity).value = 2;
	assert(ecrs.query.markChanged(host.base, entity), "markChanged records entity restoration");
	immutable guard = addEntityChecked(store);
	addComponentChecked!Amount(store, guard).value = 1;
	assert(ecrs.query.markChanged(host.base, guard), "markChanged records guard");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "Sign(entity) refreshed");
	assert(*ecrs.query.query!Sign(host, Sign.Key([guard])) == 1, "Sign(guard) computed");
	immutable inputEntity = ecrs.query.find!Input(host.base, Input.Key([entity]));
	immutable verified = ecrs.context.getComponent!(ecrs.query.Verification)(store, inputEntity).revision;
	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, guard).value = 7;
	assert(ecrs.query.markChanged(host.base, guard), "markChanged records guard edit");
	immutable before = runs;
	assert(ecrs.query.revalidateStale(host.base), "revalidateStale settled guard change");
	assert(runs == before + 2, "settling re-ran Input and IsPositive for guard");
	immutable settled = runs;
	assert(ecrs.query.upToDate!Sign(host, Sign.Key([entity])), "unrelated Sign(entity) stayed up to date");
	assert(ecrs.query.upToDate!Sign(host, Sign.Key([guard])), "cut-off Sign(guard) stayed up to date");
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "Sign(entity) reused without recomputing");
	assert(*ecrs.query.query!Sign(host, Sign.Key([guard])) == 1, "Sign(guard) reused without recomputing");
	assert(runs == settled, "no queries ran after settling");
	assert(ecrs.context.getComponent!(ecrs.query.Verification)(store, inputEntity).revision == verified, "unrelated input verification revision unchanged");

	ecrs.query.beginRevision(host.base);
	ecrs.query.markReadersStale(host.base, guard);
	assert(ecrs.context.getComponent!(ecrs.query.Verification)(store, ecrs.query.find!Input(host.base, Input.Key([guard]))).stale, "markReadersStale marked Input(guard) stale");
	assert(*ecrs.query.query!Sign(host, Sign.Key([guard])) == 1, "re-validation confirms guard unchanged");
	assert(runs == settled, "re-validation ran nothing when nothing changed");

	immutable handle = addEntityChecked(store);
	addComponentChecked!Amount(store, handle).value = 2;
	assert(ecrs.query.markChanged(host.base, handle), "markChanged records handle");
	immutable quiet = fp.dynarray.size(log.entries);
	assert(*ecrs.query.query!Wrap(host, Wrap.Key([handle])) == 0, "even Wrap reports nothing");
	assert(fp.dynarray.size(log.entries) == quiet, "even Wrap emitted no report");
	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, handle).value = 3;
	assert(ecrs.query.markChanged(host.base, handle), "markChanged records odd handle");
	assert(*ecrs.query.query!Wrap(host, Wrap.Key([handle])) == 0, "odd Wrap preserves value while emitting report");
	assert(fp.dynarray.size(log.entries) == quiet + 1, "report-only change reached parent Wrap");
	assert(fp.string.slice(log.entries[quiet]) == "odd", "odd report emitted");
	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, handle).value = 4;
	assert(ecrs.query.markChanged(host.base, handle), "markChanged records restored even handle");
	assert(*ecrs.query.query!Wrap(host, Wrap.Key([handle])) == 0, "even Wrap stops reporting");
	assert(fp.dynarray.size(log.entries) == quiet + 1, "even Wrap emitted nothing");
}

@system unittest {
	// Stable created entity ids, provenance, output ownership, owned values, and eviction.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto host = createHost(store);
	scope(exit) ecrs.query.free(host.base);

	runs = 0;
	immutable made = ecrs.query.query!Twin(host, 7).related[0];
	assert(ecrs.context.getComponent!Amount(store, made).value == 7, "Twin produced Amount");
	assert(ecrs.context.getComponent!(ecrs.query.Provenance)(store, made).origin == ecrs.registry.invalidEntity, "Twin provenance recorded invalidEntity origin");

	ecrs.query.evict!Twin(host, 7);
	assert(!ecrs.context.hasComponent!Amount(store, made), "eviction stripped Twin outputs and created entity");
	immutable remade = ecrs.query.query!Twin(host, 7).related[0];
	assert(runs == 2, "evicted Twin re-ran");
	assert(ecrs.context.getComponent!Amount(store, remade).value == 7, "remade Twin restored Amount");

	ecrs.query.beginRevision(host.base);
	const int key = 7;
	immutable queryEntity = ecrs.query.find!Twin(host.base, key);
	assert(ecrs.context.addComponent!(ecrs.query.InCycle)(store, queryEntity) !is null, "marked Twin InCycle to force re-run");
	immutable before = ecrs.query.changedAt(host.base, queryEntity);
	assert(ecrs.query.query!Twin(host, 7).related[0] == remade, "re-run reused stable created entity id");
	assert(ecrs.query.changedAt(host.base, queryEntity) == before, "equal re-run did not bump ChangedAt");

	immutable knob = addEntityChecked(store);
	addComponentChecked!Amount(store, knob).value = 1;
	assert(ecrs.query.markChanged(host.base, knob), "markChanged records knob");
	runs = 0;
	assert(*ecrs.query.query!CopiedAmount(host, CopiedAmount.Key([knob])) == 1, "CopiedAmount reads Copy output");
	immutable copy = ecrs.query.query!Copy(host, Copy.Key([knob])).related[0];
	assert(ecrs.context.getComponent!(ecrs.query.Provenance)(store, copy).origin == knob, "Copy provenance tracks origin");
	ecrs.query.beginRevision(host.base);
	assert(ecrs.query.markChanged(host.base, knob), "markChanged triggers Copy re-run");
	assert(*ecrs.query.query!CopiedAmount(host, CopiedAmount.Key([knob])) == 1, "unchanged produced content cuts off CopiedAmount");
	assert(runs == 1, "CopiedAmount did not re-run");
	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, knob).value = 2;
	assert(ecrs.query.markChanged(host.base, knob), "markChanged updates knob");
	assert(*ecrs.query.query!CopiedAmount(host, CopiedAmount.Key([knob])) == 2, "changed produced content re-runs CopiedAmount");
	assert(ecrs.query.query!Copy(host, Copy.Key([knob])).related[0] == copy, "Copy reused stable entity id");
	assert(runs == 2, "CopiedAmount re-ran once");

	immutable stamped = addEntityChecked(store);
	assert(*ecrs.query.query!Stamp(host, Stamp.Key([stamped])), "Stamp succeeded");
	assert(ecrs.context.getComponent!Amount(store, stamped).value == 9, "Stamp wrote Amount");
	immutable stampEntity = ecrs.query.find!Stamp(host.base, Stamp.Key([stamped]));
	assert(fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.Outputs)(store, stampEntity).items) == 1, "duplicate shared output deduplicated");
	ecrs.query.evict!Stamp(host, Stamp.Key([stamped]));
	assert(!ecrs.context.hasComponent!Amount(store, stamped), "evicting Stamp stripped shared output");

	liveOwned = 0;
	immutable listed = addEntityChecked(store);
	addComponentChecked!Amount(store, listed).value = 3;
	assert(fp.dynarray.slice(ecrs.query.query!Listing(host, Listing.Key([listed])).items) == [3], "Listing allocated owned value");
	ecrs.query.beginRevision(host.base);
	assert(ecrs.query.markChanged(host.base, listed), "markChanged forces equal Listing re-run");
	assert(fp.dynarray.slice(ecrs.query.query!Listing(host, Listing.Key([listed])).items) == [3], "equal Listing re-run dropped temporary");
	assert(liveOwned == 1, "equal Listing kept single live allocation");
	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, listed).value = 4;
	assert(ecrs.query.markChanged(host.base, listed), "markChanged updates Listing value");
	assert(fp.dynarray.slice(ecrs.query.query!Listing(host, Listing.Key([listed])).items) == [4], "updated Listing replaced value");
	assert(liveOwned == 1, "replaced Listing finalized previous value");
	ecrs.query.evict!Listing(host, Listing.Key([listed]));
	assert(liveOwned == 0, "evicting Listing finalized owned value");
}

@system unittest {
	// Compaction and explicit renumbering rewrite query entities, keys, values, and dependencies.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto host = createHost(store);
	scope(exit) ecrs.query.free(host.base);

	immutable spare = addEntityChecked(store);
	immutable entity = addEntityChecked(store);
	addComponentChecked!Amount(store, entity).value = 1;
	assert(ecrs.query.markChanged(host.base, entity), "markChanged records entity");
	runs = 0;
	assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == 1, "initial Sign computed");
	assert(runs == 3, "initial Sign ran three queries");
	assert(ecrs.context.removeEntity(store, spare), "removed spare entity");
	assert(ecrs.query.compact(host.base), "compact succeeded");

	immutable moved = cast(ecrs.registry.EntityId) (entity - 1);
	assert(ecrs.context.getComponent!Amount(store, moved).value == 1, "entity shifted down after compact");
	assert(*ecrs.query.query!Sign(host, Sign.Key([moved])) == 1, "Sign found by remapped key");
	assert(*ecrs.query.query!IsPositive(host, IsPositive.Key([moved])), "IsPositive found by remapped key");
	assert(runs == 3, "remapped lookups did not re-run");
	ecrs.query.beginRevision(host.base);
	assert(*ecrs.query.query!Sign(host, Sign.Key([moved])) == 1, "re-validation after compact ran nothing");
	assert(runs == 3, "unchanged revision ran nothing");

	ecrs.query.beginRevision(host.base);
	ecrs.context.getForWriting!Amount(store, moved).value = -2;
	assert(ecrs.query.markChanged(host.base, moved), "markChanged reached moved entity readers");
	assert(*ecrs.query.query!Sign(host, Sign.Key([moved])) == -1, "Sign updated after editing moved entity");
	assert(runs == 6, "edit on moved entity propagated to all three queries");

	runs = 0;
	immutable made = ecrs.query.query!Twin(host, 5).related[0];
	immutable count = fp.dynarray.size(store.indexTable);
	fp.dynarray.DynamicArray!size_t order;
	scope(exit) fp.dynarray.free(order);
	foreach (i; 0 .. count) assert(fp.dynarray.pushBack(order, i == 0 ? 0 : count - i), "pushed reverse permutation");
	assert(ecrs.query.renumber(host.base, fp.dynarray.slice(order)), "explicit renumber succeeded");
	immutable renamed = cast(ecrs.registry.EntityId) (count - made);
	assert(ecrs.query.query!Twin(host, 5).related[0] == renamed, "Twin value remapped under renumber");
	assert(runs == 1, "Twin did not re-run under renumber");
	assert(ecrs.context.getComponent!Amount(store, renamed).value == 5, "renamed entity kept Amount");

	immutable doomed = addEntityChecked(store);
	addComponentChecked!Amount(store, doomed).value = 3;
	assert(ecrs.query.markChanged(host.base, doomed), "markChanged records doomed");
	assert(*ecrs.query.query!Sign(host, Sign.Key([doomed])) == 1, "Sign(doomed) cached");
	assert(ecrs.context.removeEntity(store, doomed), "removed doomed entity");
	assert(ecrs.query.compact(host.base), "compact after removal succeeded");
	assert(ecrs.query.buildDependents(host.base), "buildDependents skipped invalidEntity reads");
	assert(!ecrs.context.hasComponent!(ecrs.query.ReadBy)(store, ecrs.registry.invalidEntity), "invalidEntity never gains ReadBy");

	assert(*ecrs.query.query!Resolve(host, 0) == 0, "Resolve(0) cached");
	assert(ecrs.context.removeEntity(store, ecrs.query.find!Resolve(host.base, 0)), "removed Resolve(0) entity");
	assert(ecrs.query.compact(host.base), "compact left dead index entry");
	assert(ecrs.query.find!Resolve(host.base, 0) == ecrs.registry.invalidEntity, "removed Resolve(0) no longer found");
	assert(*ecrs.query.query!Resolve(host, 0) == 0, "Resolve(0) recreated in dead slot");
	assert(ecrs.query.find!Resolve(host.base, 0) != ecrs.registry.invalidEntity, "Resolve(0) found again");

	{
		auto other = ecrs.context.create();
		scope(exit) ecrs.context.free(other);
		auto host2 = createHost(other);
		scope(exit) ecrs.query.free(host2.base);
		immutable input = addEntityChecked(other);
		addComponentChecked!Amount(other, input).value = 1;
		assert(ecrs.query.markChanged(host2.base, input), "markChanged on second store");
		assert(*ecrs.query.query!Input(host2, Input.Key([input])) == 1, "Input cached on second store");
		assert(*ecrs.query.query!Resolve(host2, 0) == 0, "Resolve(0) cached on second store");
		assert(ecrs.context.removeEntity(other, input), "removed input entity");
		assert(*ecrs.query.query!Resolve(host2, 1) == 0, "Resolve(1) avoided reusing removed input id");
		assert(!ecrs.context.hasComponent!(ecrs.query.Hooks)(other, input), "removed input id does not hold query Hooks");
	}
}

@system unittest {
	// A thread moving among more engines than it remembers reclaims its own owner id on each.
	enum size_t engineCount = 6;
	ecrs.context.Context[engineCount] stores;
	TestHost[engineCount] hosts;
	foreach (i; 0 .. engineCount) {
		stores[i] = ecrs.context.create();
		hosts[i] = createHost(stores[i]);
	}
	scope(exit) foreach (i; 0 .. engineCount) {
		ecrs.query.free(hosts[i].base);
		ecrs.context.free(stores[i]);
	}
	foreach (round; 0 .. 2 * ecrs.query.maxThreads) {
		foreach (i; 0 .. engineCount) assert(*ecrs.query.query!Resolve(hosts[i], 0) == 0, "Resolve(0) succeeded across engine rotations");
	}
	foreach (i; 0 .. engineCount) assert(hosts[i].ownerIdsIssued == 1, "owner slot recycled across demands");
}

@system unittest {
	// Cycles, reported chains, unsigned keys, depth frame tracking, and depth limit.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	TestLog log;
	scope(exit) freeLog(log);
	auto host = createHost(store, &log);
	scope(exit) ecrs.query.free(host.base);

	assert(*ecrs.query.query!Resolve(host, -1) == -1, "cycle returned sentinel");
	assert(fp.dynarray.size(log.entries) == 1, "cycle emitted one report");
	assert(fp.string.slice(log.entries[0]) == "cycle: Resolve(-1) -> Resolve(-3) -> Resolve(-2) -> Resolve(-1)", "cycle report formatted chain");
	assert(ecrs.context.hasComponent!(ecrs.query.InCycle)(store, ecrs.query.find!Resolve(host.base, -1)), "cycle head marked InCycle");

	ecrs.query.beginRevision(host.base);
	assert(*ecrs.query.query!Resolve(host, -1) == -1, "cycle re-ran in new revision");
	assert(fp.dynarray.size(log.entries) == 2, "cycle re-reported in new revision");

	assert(*ecrs.query.query!Spin(host, 7) == 0, "self-cycle with unsigned key returned 0");
	assert(fp.string.slice(log.entries[2]) == "cycle: Spin(7) -> Spin(7)", "unsigned self-cycle chain formatted");

	assert(*ecrs.query.query!Depth(host, 0) == 3, "Depth verified claim frame indices");
	foreach (k; 0 .. 4) assert(ecrs.context.getComponent!(ecrs.query.Claim)(store, ecrs.query.find!Depth(host.base, k)).owner == 0, "completed Depth queries released claim owner");

	clearLog(log);
	version (WebAssembly) {
		enum long deepTarget = 20;
		enum size_t depthCap = 12;
		enum prefix = "depth(12): Resolve(";
	} else {
		enum long deepTarget = ecrs.query.defaultDepthLimit - 8;
		enum size_t depthCap = 64;
		enum prefix = "depth(64): Resolve(";
	}
	assert(*ecrs.query.query!Resolve(host, deepTarget) == 0, "chain within depth limit resolved");
	assert(fp.dynarray.size(log.entries) == 0, "chain within limit emitted no report");
	assert(ecrs.context.getComponent!(ecrs.query.Claim)(store, ecrs.query.find!Resolve(host.base, deepTarget)).owner == 0, "deep chain released claim owner");

	host.depthLimit = depthCap;
	assert(*ecrs.query.query!Resolve(host, 2 * ecrs.query.defaultDepthLimit) == -1, "chain past depthLimit stopped cleanly");
	assert(fp.dynarray.size(log.entries) == 1, "depth limit emitted one report");
	assert(fp.string.slice(log.entries[0])[0 .. prefix.length] == prefix, "depth limit report formatted query description");

	clearLog(log);
	assert(*ecrs.query.query!Unsigned(host, 3), "Unsigned self-cycle returned true");
	assert(fp.string.slice(log.entries[0]) == "cycle: Unsigned(3) -> Unsigned(3)", "Unsigned cycle formatted");
}

@system unittest {
	// Cycle fallbacks: coinductive graph equality, reset of provisional answers, and nested fallbacks.
	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	auto host = createHost(store);
	scope(exit) ecrs.query.free(host.base);

	ecrs.registry.EntityId makeNode(int label) {
		immutable entity = addEntityChecked(store);
		addComponentChecked!Node(store, entity).label = label;
		return entity;
	}
	void link(ecrs.registry.EntityId entity, ecrs.registry.EntityId first, ecrs.registry.EntityId second = ecrs.registry.invalidEntity) {
		auto node = &ecrs.context.getForWriting!Node(store, entity);
		node.related[0] = first;
		node.related[1] = second;
		node.count = second == ecrs.registry.invalidEntity ? 1 : 2;
	}

	immutable nodeLeft = makeNode(1);
	immutable nodeRightA = makeNode(1);
	immutable nodeRightB = makeNode(1);
	link(nodeLeft, nodeLeft);
	link(nodeRightA, nodeRightB);
	link(nodeRightB, nodeRightA);
	assert(*ecrs.query.query!Equal(host, Pair([nodeLeft, nodeRightA])), "coinductive self-cycle equals 2-cycle");
	assert(!ecrs.context.hasComponent!(ecrs.query.ProvisionalOn)(store, ecrs.query.find!Equal(host.base, Pair([nodeLeft, nodeRightB]))), "provisional mark cleared on completion");

	immutable leafX = makeNode(2);
	immutable leafY = makeNode(3);
	immutable firstHead = makeNode(1);
	immutable secondHead = makeNode(1);
	immutable secondChild = makeNode(1);
	link(leafX, leafX);
	link(leafY, leafY);
	link(firstHead, firstHead, leafX);
	link(secondHead, secondChild, leafY);
	link(secondChild, secondHead, leafX);
	assert(!*ecrs.query.query!Equal(host, Pair([firstHead, secondHead])), "inequality rejects outer pair");
	immutable provisional = ecrs.query.find!Equal(host.base, Pair([firstHead, secondChild]));
	assert(ecrs.context.getComponent!(ecrs.query.Verification)(store, provisional).revision == 0, "provisional inner pair reset after head failed");
	equalRuns = 0;
	assert(!*ecrs.query.query!Equal(host, Pair([firstHead, secondChild])), "re-demanding reset inner pair computes false");
	assert(equalRuns == 1, "reset inner pair ran once");

	immutable outerA = makeNode(1);
	immutable outerB = makeNode(1);
	immutable midA = makeNode(1);
	immutable midB = makeNode(1);
	immutable innerA = makeNode(1);
	immutable innerB = makeNode(1);
	link(midA, innerA, outerA);
	link(midB, innerB, outerB);
	link(innerA, midA);
	link(innerB, midB);
	link(outerA, midA);
	link(outerB, midB);
	assert(*ecrs.query.query!Equal(host, Pair([outerA, outerB])), "nested fallback outer pair equal");
	assert(*ecrs.query.query!Equal(host, Pair([midA, midB])), "nested fallback mid pair equal");
	assert(*ecrs.query.query!Equal(host, Pair([innerA, innerB])), "nested fallback inner pair equal");
	assert(!ecrs.context.hasComponent!(ecrs.query.ProvisionalOn)(store, ecrs.query.find!Equal(host.base, Pair([midA, midB]))), "mid pair cleared ProvisionalOn");
	assert(!ecrs.context.hasComponent!(ecrs.query.ProvisionalOn)(store, ecrs.query.find!Equal(host.base, Pair([innerA, innerB]))), "inner pair cleared ProvisionalOn");
}

@system unittest {
	// Allocation refusal recovery across nested fallbacks, re-validation, cycles, depth limits, and stale-index lookup.
	bool finished = false;
	for (size_t budget = 0; !finished; ++budget) {
		assert(budget < 1000, "refusal budget loop terminates");
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		TestLog log;
		scope(exit) freeLog(log);
		auto host = createHost(store, &log);
		scope(exit) ecrs.query.free(host.base);
		immutable entity = addEntityChecked(store);
		addComponentChecked!Amount(store, entity).value = -2;
		assert(ecrs.query.markChanged(host.base, entity), "markChanged records initial entity");
		bool refused = false;

		bool rationed(scope bool delegate() @nogc nothrow demand) {
			auto previous = fp.testing.limitAllocations(budget);
			immutable answered = demand();
			fp.testing.restoreAllocator(previous);
			assert(answered || host.refused, "null answer sets refused flag");
			refused |= host.refused;
			host.refused = false;
			return answered;
		}

		immutable outerA = addEntityChecked(store);
		immutable outerB = addEntityChecked(store);
		immutable midA = addEntityChecked(store);
		immutable midB = addEntityChecked(store);
		immutable innerA = addEntityChecked(store);
		immutable innerB = addEntityChecked(store);
		*addComponentChecked!Node(store, midA) = Node([innerA, outerA], 1, 2);
		*addComponentChecked!Node(store, midB) = Node([innerB, outerB], 1, 2);
		*addComponentChecked!Node(store, innerA) = Node([midA, ecrs.registry.invalidEntity], 1, 1);
		*addComponentChecked!Node(store, innerB) = Node([midB, ecrs.registry.invalidEntity], 1, 1);
		*addComponentChecked!Node(store, outerA) = Node([midA, ecrs.registry.invalidEntity], 1, 1);
		*addComponentChecked!Node(store, outerB) = Node([midB, ecrs.registry.invalidEntity], 1, 1);
		cast(void) rationed(() => ecrs.query.query!Equal(host, Pair([outerA, outerB])) !is null);
		assert(*ecrs.query.query!Equal(host, Pair([outerA, outerB])), "nested Equal recovers after refusal");
		assert(*ecrs.query.query!Equal(host, Pair([innerA, innerB])), "nested inner Equal recovers after refusal");

		void checkSign(int expected) {
			auto previous = fp.testing.limitAllocations(budget);
			auto sign = ecrs.query.query!Sign(host, Sign.Key([entity]));
			immutable answer = sign is null ? 0 : *sign;
			fp.testing.restoreAllocator(previous);
			assert(sign is null ? host.refused : answer == expected, "rationed Sign either fails cleanly or returns expected");
			refused |= host.refused;
			host.refused = false;
			assert(*ecrs.query.query!Sign(host, Sign.Key([entity])) == expected, "unrationed Sign returns expected");
		}
		checkSign(-1);

		ecrs.query.beginRevision(host.base);
		ecrs.context.getForWriting!Amount(store, entity).value = 5;
		assert(ecrs.query.markChanged(host.base, entity), "markChanged updates entity to 5");
		checkSign(1);

		immutable leafX = addEntityChecked(store);
		immutable leafY = addEntityChecked(store);
		immutable firstHead = addEntityChecked(store);
		immutable secondHead = addEntityChecked(store);
		immutable secondChild = addEntityChecked(store);
		*addComponentChecked!Node(store, leafX) = Node([leafX, ecrs.registry.invalidEntity], 2, 1);
		*addComponentChecked!Node(store, leafY) = Node([leafY, ecrs.registry.invalidEntity], 3, 1);
		*addComponentChecked!Node(store, firstHead) = Node([firstHead, leafX], 1, 2);
		*addComponentChecked!Node(store, secondHead) = Node([secondChild, leafY], 1, 2);
		*addComponentChecked!Node(store, secondChild) = Node([secondHead, leafX], 1, 2);
		auto previous = fp.testing.limitAllocations(budget);
		auto same = ecrs.query.query!Equal(host, Pair([firstHead, secondHead]));
		immutable answer = same is null || *same;
		fp.testing.restoreAllocator(previous);
		assert(same is null ? host.refused : !answer, "rationed unequal Equal either refuses or returns false");
		refused |= host.refused;
		host.refused = false;
		assert(!*ecrs.query.query!Equal(host, Pair([firstHead, secondHead])), "unequal Equal recovers after refusal");
		assert(!*ecrs.query.query!Equal(host, Pair([firstHead, secondChild])), "unequal inner Equal recovers after refusal");

		cast(void) rationed(() => ecrs.query.query!Spawn(host, 1) !is null);
		assert(ecrs.query.query!Spawn(host, 1).related[0] != ecrs.registry.invalidEntity, "Spawn recovers after refusal");
		cast(void) rationed(() => ecrs.query.query!Resolve(host, -1) !is null);
		assert(*ecrs.query.query!Resolve(host, -1) == -1, "Resolve cycle recovers after refusal");
		cast(void) rationed(() => ecrs.query.query!Unsigned(host, 3) !is null);
		assert(*ecrs.query.query!Unsigned(host, 3), "Unsigned cycle recovers after refusal");
		host.depthLimit = 4;
		cast(void) rationed(() => ecrs.query.query!Resolve(host, 8) !is null);
		assert(*ecrs.query.query!Resolve(host, 8) == -1, "depth limit recovers after refusal");
		host.depthLimit = ecrs.query.defaultDepthLimit;

		immutable spare = addEntityChecked(store);
		assert(ecrs.context.swapEntities(store, entity, spare), "swapEntities succeeded");
		previous = fp.testing.limitAllocations(0);
		auto moved = ecrs.query.query!Sign(host, Sign.Key([spare]));
		fp.testing.restoreAllocator(previous);
		assert(moved !is null, "zero-allocation stale lookup succeeded");
		assert(*moved == 1, "zero-allocation stale lookup returned cached value");
		assert(!host.refused, "zero-allocation stale lookup did not refuse");
		finished = !refused;
	}
}

@system unittest {
	// Multithreaded demands: sharing, deterministic report order, cycles, exclusive writes, reverse edges, and concurrent schedules.
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "thread pool created");
	scope(exit) bc.threadpool.free(pool);
	int[64] keys;
	foreach (i, ref key; keys) key = cast(int) i;
	immutable int[4] ring = [0, 1, 2, 3];

	auto serialStore = ecrs.context.create();
	scope(exit) ecrs.context.free(serialStore);
	TestLog serialLog;
	scope(exit) freeLog(serialLog);
	auto serialHost = createHost(serialStore, &serialLog);
	scope(exit) ecrs.query.free(serialHost.base);
	foreach (key; keys) assert(ecrs.query.query!Fan(serialHost, key) !is null, "serial Fan computed");
	foreach (key; ring) cast(void) ecrs.query.query!Ring(serialHost, key);
	auto expected = joinLog(serialLog);
	scope(exit) fp.string.free(expected);

	auto store = ecrs.context.create();
	scope(exit) ecrs.context.free(store);
	TestLog log;
	scope(exit) freeLog(log);
	auto host = createHost(store, &log);
	scope(exit) ecrs.query.free(host.base);
	host.workers = pool;
	core.atomic.atomicStore(sharedRuns, 0);
	assert(ecrs.query.demandEach!Fan(host, keys[]), "parallel Fan batch succeeded");
	assert(core.atomic.atomicLoad(sharedRuns) == 1, "Shared ran once across workers");
	foreach (key; keys) assert(*ecrs.query.query!Fan(host, key) == 100 + key, "Fan returned expected sum");
	assert(ecrs.query.demandEach!Ring(host, ring[]), "parallel Ring cycle batch succeeded");
	auto reported = joinLog(log);
	scope(exit) fp.string.free(reported);
	assert(fp.string.slice(reported) == fp.string.slice(expected), "parallel reports match serial order");
	assert(fp.dynarray.size(log.entries) == 1 + 22 + 1, "expected report count emitted");

	clearLog(log);
	ecrs.query.beginRevision(host.base);
	assert(ecrs.query.demandEach!Fan(host, keys[]), "re-validated Fan batch succeeded");
	assert(core.atomic.atomicLoad(sharedRuns) == 1, "Shared did not re-run on unchanged revision");
	assert(fp.dynarray.size(log.entries) == 1 + 22, "withheld reports replayed in order");
	assert(fp.string.slice(log.entries[0]) == "shared", "first replayed report is shared");
	assert(fp.string.slice(log.entries[1]) == "fan 0", "second replayed report is fan 0");

	assert(ecrs.query.demandEach!Twin(host, keys[0 .. 8]), "parallel Twin batch succeeded");
	foreach (key; keys[0 .. 8]) {
		assert(ecrs.context.getComponent!Amount(store, ecrs.query.query!Twin(host, key).related[0]).value == key, "Twin produced Amount on worker");
		assert(fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.CreatedEntities)(store, ecrs.query.find!Twin(host.base, key)).related) == 1, "Twin created one entity");
	}

	ecrs.registry.EntityId[4] claimed;
	foreach (ref entity; claimed) entity = addEntityChecked(store);
	ecrs.relation.Relation!1[4] claims;
	foreach (i, entity; claimed) claims[i] = ClaimOutput.Key([entity]);
	assert(ecrs.query.demandEach!ClaimOutput(host, claims[]), "parallel ClaimOutput batch succeeded");
	foreach (entity; claimed) assert(ecrs.context.getComponent!Amount(store, entity).value == 9, "ClaimOutput wrote Amount in exclusive section");

	assert(!ecrs.query.demandEach!Refuse(host, keys[0 .. 8]), "Refuse batch failed on key 5");
	assert(host.refused, "Refuse set refused flag");
	host.refused = false;
	assert(ecrs.query.demandEach!Refuse(host, keys[0 .. 5]), "Refuse batch without key 5 succeeded");
	assert(*ecrs.query.query!Refuse(host, 4) == 4, "Refuse(4) cached");

	foreach (limit; [ecrs.query.defaultDepthLimit, 2]) {
		auto chainStore = ecrs.context.create();
		scope(exit) ecrs.context.free(chainStore);
		TestLog chainLog;
		scope(exit) freeLog(chainLog);
		auto chainHost = createHost(chainStore, &chainLog);
		scope(exit) ecrs.query.free(chainHost.base);
		chainHost.workers = pool;
		chainHost.depthLimit = limit;
		assert(ecrs.query.demandEach!Chain(chainHost, keys[0 .. chainTop + 1]), "parallel Chain batch completed");
		assert(limit != ecrs.query.defaultDepthLimit || *ecrs.query.query!Chain(chainHost, 0) == chainTop, "unbounded Chain resolved to chainTop");
		assert(limit != ecrs.query.defaultDepthLimit || fp.dynarray.size(chainLog.entries) == 0, "unbounded Chain emitted no error");
	}
}

@system unittest {
	// Parallel reverse edges, buildDependents rebuilds, and refusal recovery on Wide and Fan batches.
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "thread pool created");
	scope(exit) bc.threadpool.free(pool);
	int[64] keys;
	foreach (i, ref key; keys) key = cast(int) i;

	fp.dynarray.DynamicArray!(ecrs.registry.EntityId) inputs;
	scope(exit) fp.dynarray.free(inputs);
	foreach (deferred; [false, true]) {
		auto wideStore = ecrs.context.create();
		scope(exit) ecrs.context.free(wideStore);
		auto wideHost = createHost(wideStore);
		scope(exit) ecrs.query.free(wideHost.base);
		wideHost.workers = pool;
		wideHost.edgesMissing = deferred;
		if (!inputs.isNull) fp.dynarray.clear(inputs);
		immutable wideCount = keys.length * wideReads;
		immutable firstWide = ecrs.context.addEntities(wideStore, wideCount);
		assert(firstWide != ecrs.registry.invalidEntity, "batch wide input entities created");
		foreach (i; 0 .. wideCount) {
			immutable entity = cast(ecrs.registry.EntityId) (firstWide + i);
			addComponentChecked!Amount(wideStore, entity).value = 1;
			assert(fp.dynarray.pushBack(inputs, entity), "pushed wide input entity");
		}
		wideInputs = fp.dynarray.slice(inputs);
		assert(ecrs.query.demandEach!Wide(wideHost, keys[]), "Wide batch computed");
		assert(*ecrs.query.query!Wide(wideHost, 3) == wideReads, "Wide(3) summed all reads");

		immutable unrelated = addEntityChecked(wideStore);
		ecrs.query.beginRevision(wideHost.base);
		assert(ecrs.query.markChanged(wideHost.base, unrelated), "markChanged recorded unrelated entity");
		core.atomic.atomicStore(wideRuns, 0);
		assert(ecrs.query.demandEach!Wide(wideHost, keys[]), "Wide batch skipped unrelated edit");
		assert(core.atomic.atomicLoad(wideRuns) == 0, "no Wide query re-ran on unrelated edit");

		foreach (build; 0 .. deferred ? 2 : 0) {
			assert(ecrs.query.buildDependents(wideHost.base), "buildDependents succeeded");
			assert(!wideHost.edgesMissing, "edges present after rebuild");
		}
		foreach (key; keys) assert(fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.ReadBy)(wideStore, inputs[key * wideReads]).related) == 1, "each input lists one Wide reader");
		ecrs.query.beginRevision(wideHost.base);
		ecrs.context.getForWriting!Amount(wideStore, inputs[5 * wideReads]).value = 2;
		assert(ecrs.query.markChanged(wideHost.base, inputs[5 * wideReads]), "markChanged recorded Wide(5) input edit");
		assert(ecrs.query.demandEach!Wide(wideHost, keys[]), "Wide batch updated edited slice");
		assert(core.atomic.atomicLoad(wideRuns) == 1, "only Wide(5) re-ran");
		assert(*ecrs.query.query!Wide(wideHost, 5) == wideReads + 1, "Wide(5) updated sum");
	}

	// Exercise parallel buildDependents refusal paths with > parallelEdges (5120) reads at small budgets, then full refusal recovery on a compact slice.
	for (size_t budget = 0; budget <= 6; ++budget) {
		auto wideStore = ecrs.context.create();
		scope(exit) ecrs.context.free(wideStore);
		auto wideHost = createHost(wideStore);
		scope(exit) ecrs.query.free(wideHost.base);
		wideHost.workers = pool;
		immutable wideCount = keys.length * wideReads;
		immutable firstWide = ecrs.context.addEntities(wideStore, wideCount);
		assert(firstWide != ecrs.registry.invalidEntity, "batch wide refusal entities created");
		foreach (i; 0 .. wideCount) {
			immutable entity = cast(ecrs.registry.EntityId) (firstWide + i);
			addComponentChecked!Amount(wideStore, entity).value = 1;
			inputs[i] = entity;
		}
		wideInputs = fp.dynarray.slice(inputs);
		wideHost.edgesMissing = true;
		assert(ecrs.query.demandEach!Wide(wideHost, keys[]), "Wide batch populated for parallel buildDependents refusal");
		auto allocator = fp.testing.limitAllocations(budget);
		immutable built = ecrs.query.buildDependents(wideHost.base);
		fp.testing.restoreAllocator(allocator);
		assert(built != wideHost.edgesMissing, "parallel buildDependents outcome matches edgesMissing");
	}
	for (size_t budget = 0;; budget = budget < 16 ? budget + 1 : budget * 2) {
		auto wideStore = ecrs.context.create();
		scope(exit) ecrs.context.free(wideStore);
		auto wideHost = createHost(wideStore);
		scope(exit) ecrs.query.free(wideHost.base);
		wideHost.workers = pool;
		auto smallKeys = keys[0 .. 4];
		immutable smallCount = smallKeys.length * wideReads;
		immutable firstSmall = ecrs.context.addEntities(wideStore, smallCount);
		assert(firstSmall != ecrs.registry.invalidEntity, "compact wide refusal entities created");
		foreach (i; 0 .. smallCount) {
			immutable entity = cast(ecrs.registry.EntityId) (firstSmall + i);
			addComponentChecked!Amount(wideStore, entity).value = 1;
			inputs[i] = entity;
		}
		wideInputs = fp.dynarray.slice(inputs)[0 .. smallCount];
		auto allocator = fp.testing.limitAllocations(budget);
		immutable ran = ecrs.query.demandEach!Wide(wideHost, smallKeys);
		fp.testing.restoreAllocator(allocator);
		if (!ran) wideHost.refused = false;
		immutable recorded = !wideHost.edgesMissing;
		wideHost.edgesMissing = true;
		assert(ecrs.query.demandEach!Wide(wideHost, smallKeys), "Wide batch recovered after refusal");
		allocator = fp.testing.limitAllocations(budget);
		immutable built = ecrs.query.buildDependents(wideHost.base);
		fp.testing.restoreAllocator(allocator);
		assert(built != wideHost.edgesMissing, "buildDependents outcome matches edgesMissing");
		if (ran && recorded && built) break;
	}

	for (size_t budget = 0;; budget += budget < 64 ? 1 : budget / 4) {
		auto rationedStore = ecrs.context.create();
		scope(exit) ecrs.context.free(rationedStore);
		auto rationedHost = createHost(rationedStore);
		scope(exit) ecrs.query.free(rationedHost.base);
		rationedHost.workers = pool;
		auto allocator = fp.testing.limitAllocations(budget);
		immutable ran = ecrs.query.demandEach!Fan(rationedHost, keys[]);
		fp.testing.restoreAllocator(allocator);
		if (!ran) assert(rationedHost.refused, "failed Fan batch set refused flag");
		rationedHost.refused = false;
		assert(ecrs.query.demandEach!Fan(rationedHost, keys[]), "Fan batch recovered cleanly");
		foreach (key; keys) assert(*ecrs.query.query!Fan(rationedHost, key) == 100 + key, "Fan values valid after recovery");
		if (ran) break;
	}
}

@system unittest {
	// Concurrent ecrs.schedules.parallel demands: exclusive writes, cross-thread cycles, and coinductive fallbacks.
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "thread pool created");
	scope(exit) bc.threadpool.free(pool);
	int[64] keys;
	foreach (i, ref key; keys) key = cast(int) i;

	static bool demandTwin(ref TestHost host, ref int key) @nogc nothrow {
		ecrs.query.beginReading(host.base);
		scope(exit) ecrs.query.endReading(host.base);
		auto made = ecrs.query.query!Twin(host, key);
		return made !is null && ecrs.context.getComponent!Amount(*host.store, made.related[0]).value == key;
	}
	static bool demandRing(ref TestHost host, ref int key) @nogc nothrow {
		return ecrs.query.query!Ring(host, key) !is null;
	}
	static bool demandEqual(ref TestHost host, ref Pair key) @nogc nothrow {
		auto same = ecrs.query.query!Equal(host, key);
		return same !is null && *same;
	}
	foreach (attempt; 0 .. 8) {
		auto concurrentStore = ecrs.context.create();
		scope(exit) ecrs.context.free(concurrentStore);
		TestLog concurrentLog;
		scope(exit) freeLog(concurrentLog);
		auto concurrentHost = createHost(concurrentStore, &concurrentLog);
		scope(exit) ecrs.query.free(concurrentHost.base);

		assert(ecrs.schedules.parallel!demandTwin(concurrentHost, pool, keys[]), "concurrent Twin demands succeeded");
		assert(!concurrentHost.refused, "concurrent Twin demands did not refuse");
		foreach (key; keys) assert(fp.dynarray.size(ecrs.context.getComponent!(ecrs.query.CreatedEntities)(concurrentStore, ecrs.query.find!Twin(concurrentHost.base, key)).related) == 1, "each Twin created one entity");

		int[4] entries = [0, 1, 2, 3];
		assert(ecrs.schedules.parallel!demandRing(concurrentHost, pool, entries[]), "concurrent Ring cycle resolved");
		assert(!concurrentHost.refused, "concurrent Ring cycle did not refuse");
		assert(fp.dynarray.size(concurrentLog.entries) == 1, "concurrent Ring reported cycle once");
		foreach (key; entries) assert(*ecrs.query.query!Ring(concurrentHost, key) == *ecrs.query.query!Ring(concurrentHost, 0), "all Ring entries share cycle answer");

		ecrs.registry.EntityId[6] nodes;
		foreach (ref entity; nodes) entity = addEntityChecked(concurrentStore);
		*addComponentChecked!Node(concurrentStore, nodes[2]) = Node([nodes[4], nodes[0]], 1, 2);
		*addComponentChecked!Node(concurrentStore, nodes[3]) = Node([nodes[5], nodes[1]], 1, 2);
		*addComponentChecked!Node(concurrentStore, nodes[4]) = Node([nodes[2], ecrs.registry.invalidEntity], 1, 1);
		*addComponentChecked!Node(concurrentStore, nodes[5]) = Node([nodes[3], ecrs.registry.invalidEntity], 1, 1);
		*addComponentChecked!Node(concurrentStore, nodes[0]) = Node([nodes[2], ecrs.registry.invalidEntity], 1, 1);
		*addComponentChecked!Node(concurrentStore, nodes[1]) = Node([nodes[3], ecrs.registry.invalidEntity], 1, 1);
		Pair[6] pairs = [
			Pair([nodes[0], nodes[1]]), Pair([nodes[2], nodes[3]]), Pair([nodes[4], nodes[5]]),
			Pair([nodes[1], nodes[0]]), Pair([nodes[3], nodes[2]]), Pair([nodes[5], nodes[4]]),
		];
		assert(ecrs.schedules.parallel!demandEqual(concurrentHost, pool, pairs[]), "concurrent coinductive Equal succeeded");
		assert(!concurrentHost.refused, "concurrent coinductive Equal did not refuse");
	}
}

@system unittest {
	// Schedules over a host wrapper: demanding, whenChangedAt, and incremental runSystem with custom ordering.
	auto pool = bc.threadpool.create(4);
	assert(pool !is null, "thread pool created");
	scope(exit) bc.threadpool.free(pool);

	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto host = createHost(store);
		scope(exit) ecrs.query.free(host.base);
		host.workers = pool;
		Polarity.Key[32] keys;
		foreach (i, ref key; keys) {
			immutable entity = addEntityChecked(store);
			addComponentChecked!Gauge(store, entity).value = cast(int) i - 16;
			key = Polarity.Key([entity]);
		}
		assert(ecrs.schedules.sequential(host, ecrs.query.demanding!Polarity(keys[0 .. 16]), ecrs.schedules.parallel(null, ecrs.query.demanding!Polarity(keys[16 .. $]))), "demanding batches ran in schedule");
		foreach (i, key; keys) assert(*ecrs.query.query!Polarity(host, key) == (i < 16 ? -1 : i > 16), "Polarity matched Gauge sign");
	}

	{
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		auto host = createHost(store);
		scope(exit) ecrs.query.free(host.base);
		immutable input = addEntityChecked(store);
		immutable other = addEntityChecked(store);
		addComponentChecked!Gauge(store, input).value = 1;
		assert(*ecrs.query.query!Polarity(host, Polarity.Key([input])) == 1, "initial Polarity is 1");
		immutable polarity = ecrs.query.find!Polarity(host.base, Polarity.Key([input]));
		immutable ecrs.registry.EntityId[1] watchInput = [input];
		immutable ecrs.registry.EntityId[1] watchPolarity = [polarity];

		stepRuns = 0;
		ecrs.query.Revision verified = 0;
		assert(ecrs.query.whenChangedAt(host, &scheduleStep, verified, watchInput[]), "first whenChangedAt runs");
		assert(stepRuns == 1, "step ran once");
		assert(verified == host.revision, "verified advanced to current revision");
		assert(ecrs.query.whenChangedAt(host, &scheduleStep, verified, watchInput[]), "same revision skips");
		assert(stepRuns == 1, "step skipped in same revision");

		ecrs.query.beginRevision(host.base);
		assert(ecrs.query.markChanged(host.base, other), "markChanged recorded unwatched entity");
		assert(ecrs.query.whenChangedAt(host, &scheduleStep, verified, watchInput[]), "unwatched change skipped");
		assert(stepRuns == 1, "step did not run on unwatched change");
		ecrs.query.beginRevision(host.base);
		assert(ecrs.query.markChanged(host.base, input), "markChanged recorded watched entity");
		assert(ecrs.query.whenChangedAt(host, &scheduleStep, verified, watchInput[]), "watched change ran step");
		assert(stepRuns == 2, "step ran on watched change");

		verified = 0;
		auto bound = ecrs.query.whenChangedAt(&scheduleStep, watchPolarity[]);
		assert(bound(host), "bound whenChangedAt first run");
		assert(stepRuns == 3, "bound step ran once");
		ecrs.query.beginRevision(host.base);
		ecrs.context.getForWriting!Gauge(store, input).value = 7;
		assert(ecrs.query.markChanged(host.base, input), "markChanged kept positive sign");
		assert(bound(host), "early cutoff skipped bound step");
		assert(stepRuns == 3, "step skipped after Polarity cut off");
		ecrs.query.beginRevision(host.base);
		ecrs.context.getForWriting!Gauge(store, input).value = -7;
		assert(ecrs.query.markChanged(host.base, input), "markChanged flipped sign");
		assert(bound(host), "sign flip triggered bound step");
		assert(stepRuns == 4, "step ran after Polarity changed");

		ecrs.query.beginRevision(host.base);
		assert(ecrs.query.markChanged(host.base, input), "markChanged for retry test");
		stepSucceeds = false;
		immutable before = verified;
		assert(!ecrs.query.whenChangedAt(host, &scheduleStep, verified, watchInput[]), "failed step returned false");
		assert(verified == before, "failed step preserved previous verified revision");
		assert(stepRuns == 5, "failed step ran once");
		stepSucceeds = true;
		assert(ecrs.query.whenChangedAt(host, &scheduleStep, verified, watchInput[]), "retry succeeded");
		assert(stepRuns == 6, "retry re-ran step");
	}

	static assert(ecrs.registry.hasRemapEntities!(ecrs.query.SystemState!Levels), "SystemState supports entity remapping");
	fp.string.String[2] reports;
	scope(exit) foreach (ref record; reports) fp.string.free(record);
	foreach (runIndex, workers; [null, pool]) {
		auto store = ecrs.context.create();
		scope(exit) ecrs.context.free(store);
		TestLog log;
		scope(exit) freeLog(log);
		auto host = createHost(store, &log);
		scope(exit) ecrs.query.free(host.base);
		host.workers = workers;

		ecrs.registry.EntityId[8] entities;
		foreach (i, ref entity; entities) {
			entity = addEntityChecked(store);
			addComponentChecked!Level(store, entity).value = cast(int) i - 2;
		}
		immutable outsider = addEntityChecked(store);
		immutable gauge = addEntityChecked(store);
		addComponentChecked!Gauge(store, gauge).value = 1;
		*addComponentChecked!Watch(store, entities[2]) = Watch([gauge]);
		alias MemoQuery = ecrs.query.Memo!Levels;

		void captureReports() {
			auto joined = joinLog(log);
			scope(exit) fp.string.free(joined);
			assert(fp.string.concatenate(reports[runIndex], fp.string.slice(joined)), "captured report batch");
			clearLog(log);
		}
		ecrs.query.Revision verifiedOf(ecrs.registry.EntityId entity) {
			immutable queryEntity = ecrs.query.find!MemoQuery(host.base, MemoQuery.Key([entity]));
			return queryEntity == ecrs.registry.invalidEntity ? 0 : ecrs.context.getComponent!(ecrs.query.Verification)(store, queryEntity).revision;
		}

		immutable before = core.atomic.atomicLoad(levelRuns);
		assert(ecrs.query.runSystem!Levels(host), "initial runSystem succeeded");
		assert(core.atomic.atomicLoad(levelRuns) == before + 8, "initial run visited all 8 Level entities");
		assert(ecrs.query.find!MemoQuery(host.base, MemoQuery.Key([outsider])) == ecrs.registry.invalidEntity, "outsider not visited");
		assert(fp.dynarray.size(log.entries) == 2, "two negative levels reported");
		assert(fp.string.slice(log.entries[0]) == "negative -1", "descending Order reported entity 2 first");
		assert(fp.string.slice(log.entries[1]) == "negative -2", "descending Order reported entity 1 second");
		captureReports();

		ecrs.query.beginRevision(host.base);
		immutable quiet = verifiedOf(entities[5]);
		assert(ecrs.query.System!Levels()(host), "System schedule replayed reports");
		assert(core.atomic.atomicLoad(levelRuns) == before + 8, "unchanged revision ran no Level");
		assert(fp.dynarray.size(log.entries) == 2, "two reports replayed");
		assert(verifiedOf(entities[5]) == quiet, "quiet entity not revisited");
		assert(verifiedOf(entities[0]) == host.revision, "reporting entity revisited");
		captureReports();

		ecrs.query.beginRevision(host.base);
		ecrs.context.getForWriting!Level(store, entities[6]).value = -6;
		assert(ecrs.query.markChanged(host.base, entities[6]), "markChanged updated entity 6");
		assert(ecrs.query.runSystem!Levels(host), "incremental runSystem updated entity 6");
		assert(core.atomic.atomicLoad(levelRuns) == before + 9, "only entity 6 re-ran");
		assert(fp.dynarray.size(log.entries) == 3, "three reports emitted");
		assert(verifiedOf(entities[5]) == quiet, "quiet entity still untouched");
		captureReports();

		ecrs.query.beginRevision(host.base);
		immutable entered = addEntityChecked(store);
		addComponentChecked!Level(store, entered).value = -9;
		assert(ecrs.query.markChanged(host.base, entered), "markChanged added entered entity");
		assert(ecrs.context.removeComponent!Level(store, entities[0]), "removed Level tag from entity 0");
		assert(ecrs.query.markChanged(host.base, entities[0]), "markChanged notified tag removal");
		assert(ecrs.query.runSystem!Levels(host), "runSystem handled domain entry and exit");
		assert(core.atomic.atomicLoad(levelRuns) == before + 10, "only entered entity ran");
		assert(fp.dynarray.size(log.entries) == 3, "exited entity stopped reporting while entered started");
		assert(verifiedOf(entities[0]) == 0, "exited entity memo evicted");
		captureReports();

		ecrs.query.beginRevision(host.base);
		ecrs.context.getForWriting!Gauge(store, gauge).value = 5;
		assert(ecrs.query.markChanged(host.base, gauge), "markChanged updated gauge without sign flip");
		assert(ecrs.query.runSystem!Levels(host), "early cutoff skipped dependent entity");
		assert(core.atomic.atomicLoad(levelRuns) == before + 10, "early cutoff prevented rerun");
		captureReports();

		ecrs.query.beginRevision(host.base);
		ecrs.context.getForWriting!Gauge(store, gauge).value = -5;
		assert(ecrs.query.markChanged(host.base, gauge), "markChanged flipped gauge sign");
		assert(ecrs.query.runSystem!Levels(host), "sign flip reran dependent entity");
		assert(core.atomic.atomicLoad(levelRuns) == before + 11, "dependent entity reran once");
		assert(fp.dynarray.size(log.entries) == 4, "dependent entity emitted fourth report");
		captureReports();

		ecrs.query.beginRevision(host.base);
		host.edgesMissing = true;
		assert(ecrs.query.runSystem!Levels(host), "edgesMissing triggered full domain scan");
		assert(verifiedOf(entities[5]) == host.revision, "full scan visited quiet entity");
		assert(ecrs.query.buildDependents(host.base), "rebuilt dependents");
		captureReports();

		ecrs.query.beginRevision(host.base);
		immutable late = addEntityChecked(store);
		addComponentChecked!Level(store, late).value = -1;
		foreach (i; 0 .. 2 * ecrs.context.entityCount(store)) assert(ecrs.query.markChanged(host.base, late), "overflowed change log");
		ecrs.query.beginRevision(host.base);
		assert(!ecrs.query.changesSince(host.base, ecrs.context.findSingletonForWriting!(ecrs.query.SystemState!Levels)(store).cursor).complete, "change log overflow detected");
		assert(ecrs.query.runSystem!Levels(host), "log overflow triggered full scan");
		assert(verifiedOf(entities[5]) == host.revision, "overflow full scan visited quiet entity");
		assert(verifiedOf(late) == host.revision, "overflow full scan found late entity");
		assert(fp.dynarray.size(log.entries) == 5, "late entity reported");
		captureReports();
	}
	assert(fp.string.slice(reports[0]) == fp.string.slice(reports[1]), "serial and parallel system reports match identically");
}
