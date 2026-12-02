# Agent guidelines for libecrs

`libecrs` (`ecrs.*`) is the entity-component-relation store built on `libfp` and `bc-threads` under `-betterC` on LDC.
Read `STYLE.md` before writing or reviewing code.

## Commands

| Check | Command |
| --- | --- |
| Unittests | `dub test --compiler=ldc2` |
| Documentation examples | `python3 tools/doctest.py` |
| Layering, naming, style | `python3 tools/lint.py` |
| Coverage | `python3 tools/coverage.py` |
| wasm32-wasi (single-threaded) | `python3 tools/wasi.py --node --single-threaded` |
| wasm32-wasi (threaded) | `python3 tools/wasi.py --node` |

`tests/datalog_hammer.d` is part of the unittest runner, and the `datalog-bench` configuration is separate.
`tools/lint.py` and `tools/doctest.py` enforce the mechanical rules (imports, naming (in DDoc examples and README code too), assert messages, member functions and `private` members, `bool` and `out` parameters, test annotations and module order, packed conditionals, tab indentation, layering, 70-line functions, recursion bounds, comment formatting and length, Python docstrings and ordering, and public DDoc examples); `python3 tools/lint.py --review` also lists, without failing, findings that need a reader's judgment.

## Toolchain and `-betterC` gotchas

- **LDC only.** `libfp` refuses DMD.
- **`tests/runner.d` is explicit.** `-betterC` has no unittest runner, so add every new module with unittests to `tests/runner.d` or its tests silently do not run.
- **No `Nullable` of a slice.** Return `std.typecons.Nullable` only of a struct or pointer, never a slice or non-aggregate value; otherwise `toHash` pulls in druntime and breaks `-betterC` / MSVC linking.
- **`@nogc nothrow:` propagation.** Do not repeat `@nogc nothrow` on declarations covered by a label (including inside `version` and `static if`), but members of non-template structs/unions and hooks of non-template structs inside functions or `unittest` must state them explicitly.

## Layering

`libfp` is the bottom of the stack; `bc-threads` builds on it; `libdiagnose`, `libECRS`, `Mizu` and `bc-fetch` on those; `DOIRcore` and `DOIR` on all of them.

- Put code in the lowest library that has everything it needs; keep `libecrs` to entities, components, relations, and queries, and add general helpers to `libfp` or `bc-threads` instead.
- Never import `core.sys.*` or `core.stdc.*` or call OS APIs directly; reach the OS and C runtime through `libfp` and `bc-threads`.
- View a plain field atomically through `bc.platform.asShared`, never a hand-written `cast(shared …)`.
- Hold owned memory in a struct through `fp.lifecycle.Owned`, and compare and hash through `fp.lifecycle.equal` and `fp.lifecycle.contentHash` (never `memcmp` or raw struct bytes).
- Write a component in place only through `ecrs.context.getForWriting`, `findForWriting`, `ensureComponent` or `setComponent`; `getComponent` and `findComponent` are for reading.
- When a pattern moves into a lower library, add the old pattern to `PUSHED` in every package's `tools/lint.py` with the replacement as its hint.

## Verification and bugs

- Give every data structure with invariants a `validateInvariants` function asserted at write and read boundaries (`python3 tools/lint.py --report` prints asserts per function).
- Give every stateful structure or input function a seeded test using `fp.algorithms.Random` and `fp.testing.limitAllocations`, checking against a simple model and verifying refused calls leave arguments unchanged.
- Put test-only helpers inside `version(unittest)` in D and in test files in Python; prefer merging new cases into existing tests covering the same section.
- Keep test coverage as close to 100% as possible (`python3 tools/coverage.py`); every uncovered line needs a reason.
- If you find a bug while working, fix it with a test that would have caught it rather than only reporting it, unless the fix would take a long time.
