# libECRS, version 2

This is the `V2` branch of libECRS: the entity store specified in Lean 4, and the place its implementation will follow.
It is a separate history from `master` (C++) and `D`, and shares no code with them.

The specification is the store.
An implementation is correct when every operation gives what this specification computes; pages, pools, handles and memory layout are its own business.

## Contents

`specification/` is a Lean package, `ecrs-specification`, with library `EcrsSpecification`:

| Module | What |
| --- | --- |
| `00_Store` | Entities, components, schemas and stores; the operations on them; bringing one store into another. |
| `01_Changes` | What a piece of work did to a store, as plain data, so that work can run side by side and be applied afterwards. |
| `02_Bytes` | Numbers, flags, text and lists as bytes, for any binary format. |
| `03_File` | The file layout of a store, its writer and its checking reader. |

The proofs are in `Proofs/`:

| Rule | What is proved |
| --- | --- |
| `[EC-Set]`, `[EC-Remove]`, `[EC-Holders]` | Reading gives back what was attached, and nothing else changes. |
| `[EC-Preserve]` | Every operation keeps a store well formed. |
| `[EC-Append-Get]` | Bringing a store into another gives a well-formed store and loses nothing of either. |
| `[EC-AnyOrder]` | Work that made no entities and wrote to different places can be applied in any order. |
| `[EC-RoundTrip]` | Every well-formed store reads back from its file equal. |

The state of a store, and changes as values, follow [Core ECS](https://doi.org/10.1145/3763050).
Queries and systems are left to the programs that use a store.

## Building

```sh
cd specification
lake build
```

`lake build` runs every `#guard` and checks every proof.
The Lean version is pinned in `specification/lean-toolchain`.

## Using it from another Lean package

```toml
[[require]]
name = "ecrs-specification"
path = "../libECRS/specification"
```

Then `import EcrsSpecification.«00_Store»`.

## License

[Apache License 2.0 with LLVM exceptions](LICENSE) (`Apache-2.0 WITH LLVM-exception`).
