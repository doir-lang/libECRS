# libECRS

An entity-component-relation-system (ECRS) store, stratified semi-naive Datalog engine, and demand-driven incremental query engine for `-betterC` D, built on [libfp](https://github.com/doir-lang/libfp) and [bc-threads](https://github.com/doir-lang/bc-threads).

## Mental model and constraints

- **Everything lives in one store:** Entities are numeric `EntityId`s (`0` is reserved), components are plain-data structs stored in stable per-type pages that never move while alive, and relations are components holding entity ids (`Relates!n` / `Relates`).
- **Explicit read vs. write access:** `getComponent` and `findComponent` return `const` pointers and record no mutation.
  Writes go through `getForWriting`, `findForWriting`, `ensureComponent`, or `setComponent` so schedules (`untilStable`, `whenChanged`) observe real changes only.
- **Transactional rollbacks and remapping:** `Context` journals changes so rollbacks restore state without allocating, and `remapEntities` rewrites every registered `Relates` holder in one pass.
- **Plain data and free functions:** Operate on `Context`, storages, and schedules with qualified types, factories, and `free` (`ecrs.context.create`, `ecrs.context.free`), and UFCS via selective imports (`context.addEntity()`, `context.getComponent!Size(entity)`).
- **LDC only:** Depends on `libfp` and `bc-threads`, which reject DMD at compile time.

## Quick start

```d
static import ecrs.context;
import ecrs.context : addComponent, addEntity, getComponent;
static import ecrs.registry;
static import fp.io;

struct Size { float width, height; }

extern(C) int main() {
	if (!ecrs.registry.register!Size()) return 1; // Optional, will be done automatically internally
	scope(exit) ecrs.registry.free();

	auto context = ecrs.context.create();
	scope(exit) ecrs.context.free(context);

	auto entity = context.addEntity();
	if (entity == ecrs.registry.invalidEntity) return 1;

	auto size = context.addComponent!Size(entity);
	if (size is null) return 1;
	*size = Size(1, 2);

	auto read = context.getComponent!Size(entity);
	cast(void) fp.io.print(entity, ": ", read.width, ", ", read.height, '\n');
	return 0;
}
```

See [examples/simple.d](examples/simple.d), [examples/simpsons.d](examples/simpsons.d), and [examples/typeinference.d](examples/typeinference.d) for fuller tours of the store and Datalog engine.

## File map

Files are listed in recommended bottom-up reading order: hooks and store foundations first, then `Context`, serialization, schedules and tree views, Datalog, and the umbrella re-export.

### Library (`source/ecrs/`)

| Path | Module | Role |
| --- | --- | --- |
| [source/ecrs/hooks.d](source/ecrs/hooks.d) | `ecrs.hooks` | `EntityId`, `invalidEntity`, `RelationTrait`, `RelationShape`, `Hooks`, and compile-time hook reflection (`hooksFor!T`, `shapeFor!T`). |
| [source/ecrs/registry.d](source/ecrs/registry.d) | `ecrs.registry` | Stable numeric component type ids, names, sizes, relation traits, and lifecycle/remap hook tables. |
| [source/ecrs/storage.d](source/ecrs/storage.d) | `ecrs.storage` | Per-type paged component storage whose elements never move while alive. |
| [source/ecrs/relation.d](source/ecrs/relation.d) | `ecrs.relation` | Fixed- and dynamic-arity relations (`Relation!n`, `Relates`, `RelatesEach`) and id remapping. |
| [source/ecrs/context/store.d](source/ecrs/context/store.d) | `ecrs.context.store` | The `Context` database: entities, components, singletons, concurrency guards, and invariants. |
| [source/ecrs/context/remap.d](source/ecrs/context/remap.d) | `ecrs.context.remap` | Entity renumbering, compaction, remap hooks, and storage sorting. |
| [source/ecrs/serialization.d](source/ecrs/serialization.d) | `ecrs.serialization` | Binary save/load of a `Context` preserving entity ids, with hooks for pointer-holding components. |
| [source/ecrs/context/transaction.d](source/ecrs/context/transaction.d) | `ecrs.context.transaction` | Journaled transactions (`beginTransaction`, `commitTransaction`, `rollbackTransaction`) and concurrent write phases. |
| [source/ecrs/context/package.d](source/ecrs/context/package.d) | `ecrs.context` | Public re-export of `Context` store, transactions, and entity remapping. |
| [source/ecrs/schedules.d](source/ecrs/schedules.d) | `ecrs.schedules` | Sequential, parallel (`bc.threadpool`), fixed-point (`untilStable`), and change-driven (`whenChanged`) system schedules. |
| [source/ecrs/tree.d](source/ecrs/tree.d) | `ecrs.tree` | Read-only entity-tree views bridging `ecrs.context` components to `fp.tree` algorithms. |
| [source/ecrs/datalog/program.d](source/ecrs/datalog/program.d) | `ecrs.datalog.program` | Datalog atoms, rules, `Program` lifecycle, and relation declarations. |
| [source/ecrs/datalog/index.d](source/ecrs/datalog/index.d) | `ecrs.datalog.index` | Tuple scanning, radix sorting, deduplicated insertion, and lazy column indexes. |
| [source/ecrs/datalog/solver.d](source/ecrs/datalog/solver.d) | `ecrs.datalog.solver` | Stratified semi-naive evaluation, parallel joins, queries, and the `Evaluation` schedule. |
| [source/ecrs/datalog/package.d](source/ecrs/datalog/package.d) | `ecrs.datalog` | Public re-export of the Datalog program and solver modules. |
| [source/ecrs/query/components.d](source/ecrs/query/components.d) | `ecrs.query.components` | Per-entity revision, dependency, provenance, ownership, and system state components for queries. |
| [source/ecrs/query/types.d](source/ecrs/query/types.d) | `ecrs.query.types` | `QueryEngine`, `ReportHooks`, host-wrapper traits (`isQueryEngine`), `QueryTable`, exclusive sections, and striped entity locks. |
| [source/ecrs/query/runtime.d](source/ecrs/query/runtime.d) | `ecrs.query.runtime` | Query body runtime: dependency reads, entity/component production, revision boundaries, change log, and compaction/renumbering. |
| [source/ecrs/query/execution.d](source/ecrs/query/execution.d) | `ecrs.query.execution` | Demand-driven query execution, early cutoff, cycle detection and fallbacks, parallel `demandEach`, and `revalidateStale`. |
| [source/ecrs/query/schedules.d](source/ecrs/query/schedules.d) | `ecrs.query.schedules` | Query-backed schedules (`demanding`, `whenChangedAt`) and incremental memoized systems (`Memo`, `runSystem`, `System`). |
| [source/ecrs/query/package.d](source/ecrs/query/package.d) | `ecrs.query` | Public re-export of all `ecrs.query.*` modules. |
| [source/ecrs/package.d](source/ecrs/package.d) | `ecrs` | Public re-export of all `ecrs.*` modules. |

### Examples, tests, and tools

| Path | Role |
| --- | --- |
| [examples/simple.d](examples/simple.d) | Core API tour: registration, entities, components, and iteration. |
| [examples/simpsons.d](examples/simpsons.d) | Datalog rules over a family tree. |
| [examples/typeinference.d](examples/typeinference.d) | Type inference expressed as Datalog rules. |
| [tests/runner.d](tests/runner.d) | `-betterC` unittest runner (add new modules with unittests here). |
| [tests/store_hammer.d](tests/store_hammer.d) | Seeded randomized stress test of `Context` and transactions. |
| [tests/datalog_hammer.d](tests/datalog_hammer.d) | Seeded randomized stress test of `ecrs.datalog`. |
| [tools/datalog_bench.d](tools/datalog_bench.d) | Datalog throughput benchmark (`--config=datalog-bench`). |
| [tools/lint.py](tools/lint.py) | Enforces the rules in [AGENTS.md](AGENTS.md). |
| [tools/doctest.py](tools/doctest.py) | Compiles and runs every DDoc example and checks for missing docs. |
| [tools/coverage.py](tools/coverage.py) | Per-module line coverage under plain D. |
| [tools/wasi.py](tools/wasi.py) | Builds and runs tests on `wasm32-wasi` (threaded or `--single-threaded`). |
| [tests/wasi/](tests/wasi/) | Browser and Node WASI worker harness. |

## Building and testing

Requires [dub](https://dub.pm) and LDC.

```sh
dub test --compiler=ldc2                       # build and run all unittests
dub run --config=simple --compiler=ldc2        # core API tour
dub run --config=simpsons --compiler=ldc2      # Datalog family-tree example
dub run --config=typeinference --compiler=ldc2 # Datalog type-inference example
python3 tools/doctest.py                       # compile and run all DDoc examples
python3 tools/lint.py                          # check AGENTS.md rules
python3 tools/coverage.py                      # per-module coverage (-v for uncovered lines)
```

For Datalog benchmarking:

```sh
dub build --config=datalog-bench --compiler=ldc2 --build=release
./bin/datalog-bench 1                          # args: size scale [workload filter]
```

## WebAssembly

```sh
python3 tools/wasi.py --node                     # threaded wasm32-wasip1-threads under Node
python3 tools/wasi.py --node --single-threaded   # inline pool fallback without atomics
python3 tools/wasi.py --serve                    # threaded browser test runner
```

Threaded WASI builds require an LDC newer than 1.43 (with [ldc-developers/ldc#5268](https://github.com/ldc-developers/ldc/pull/5268)); set `DC` or pass `--single-threaded`.
[tools/wasi.py](tools/wasi.py) downloads `wasi-sdk` into `bin/wasi-sdk` on first use (override with `WASI_SYSROOT` and `WASI_BUILTINS`).

## Profiling

Build with `DFLAGS="--frame-pointer=all"` (so dependencies get frame pointers too) and record with `--call-graph fp`:

```sh
DFLAGS="--frame-pointer=all" dub build --config=datalog-bench --compiler=ldc2 --build=release-debug --force
perf record --call-graph fp -e cpu_core/cycles/ -- ./bin/datalog-bench 1 "left-linear serial"
perf script > perf.script
```

Key gotchas when profiling on Linux:
- Without `--frame-pointer=all`, `--call-graph dwarf` drops most frames and throttles sampling.
- Use `-e cpu_core/cycles/` on hybrid CPUs so `cpu_atom` and `cpu_core` samples are not mixed.
- Set `sudo sysctl kernel.perf_event_paranoid=1` if kernel frames show up as unresolvable `0xffffffff...` addresses.
- Pass a workload substring to `bin/datalog-bench` to profile one workload and pool size at a time.

## Contributing

Read [AGENTS.md](AGENTS.md) for code style, layering, and testing rules.
