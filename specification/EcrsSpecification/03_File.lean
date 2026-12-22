import EcrsSpecification.«00_Store»
import EcrsSpecification.«02_Bytes»

/-!
# Stores in Files

A store is written to bytes and read back.
A program's own file format is its magic and version followed by this, so its files need no layout of their own.
-/

namespace Ecrs

/-- The field kinds, by their number in a file. -/
def FieldKind.all : List FieldKind := [.entity, .entities, .u8, .u32, .i32, .u64, .bytes]

def FieldKind.tag (kind : FieldKind) : Nat := FieldKind.all.idxOf kind

/-! ## Writing -/

/-- **[EC-Layout] The layout of a store.**

```
store     := list(component) made:uleb strings:list(list(u8)) rows
component := id:uleb name:string list(string kind:uleb) partitioned:u8
rows      := count:uleb row*
row       := gap:uleb payload                              -- the next holder of the same component
           | 0 component:uleb partition:uleb entity:uleb payload
payload   := field*                                        -- one for each field of the component
field     := entity:uleb | list(entity:uleb) | uleb | sleb | string:uleb
```

- Rows are in the store's order (`[EC-Order]`), so a row whose component and partition are the one before's is written as the distance between the two entities, mostly one byte.
- `i32` is signed (`sleb`) and the other integers are not.
- Bytes are written once, in `strings`, and a field gives their place there.
- The schema is in the file, so a reader knows every payload's shape, and matches components by name when it brings the store into its own (`[EC-Append]`).
- Equal stores are written as the same bytes, whatever order they were built in. -/
def encodeComponent (c : Component) : List UInt8 :=
  uleb c.id ++ encodeString c.name ++ encodeList (fun f => encodeString f.1 ++ uleb f.2.tag) c.fields ++
    encodeFlag c.partitioned

def encodeField (strings : List (List UInt8)) (kind : FieldKind) : Field → List UInt8
  | .entity e => uleb e
  | .entities es => encodeList uleb es
  | .integer i => if kind == .i32 then sleb i else uleb i.toNat
  | .bytes bs => uleb (strings.idxOf bs)

def encodePayload (strings : List (List UInt8)) (fields : List (String × FieldKind)) (payload : List Field) : List UInt8 :=
  (fields.zip payload).flatMap fun (field, value) => encodeField strings field.2 value

def encodeKey (previous key : Key) : List UInt8 :=
  if previous.component = key.component ∧ previous.partition = key.partition ∧ previous.entity < key.entity then
    uleb (key.entity - previous.entity)
  else uleb 0 ++ uleb key.component ++ uleb key.partition ++ uleb key.entity

/-- The rows after the one at `previous`. -/
def encodeRows (schema : Schema) (strings : List (List UInt8)) : Key → List (Key × List Field) → List UInt8
  | _, [] => []
  | previous, (key, payload) :: rest =>
    encodeKey previous key ++ encodePayload strings (((schema.component? key.component).map (·.fields)).getD []) payload ++
      encodeRows schema strings key rest

/-- The key before every other. -/
def Key.first : Key := ⟨0, 0, 0⟩

/-- Every string a store holds, once each, in the order of its rows. -/
def Store.strings (s : Store) : List (List UInt8) :=
  (s.table.toList.flatMap fun (_, payload) => payload.filterMap fun
    | .bytes bs => some bs
    | _ => none).eraseDups

def encodeStore (s : Store) : List UInt8 :=
  encodeList encodeComponent s.schema ++ uleb s.made ++ encodeList (encodeList fun b => [b]) s.strings ++
    uleb s.table.toList.length ++ encodeRows s.schema s.strings Key.first s.table.toList

/-! ## Reading -/

def readKind : Decoder FieldKind := do
  let n ← readUleb
  match FieldKind.all[n]? with
  | some kind => pure kind
  | none => throw s!"unknown field kind {n}"

def readComponent : Decoder Component := do
  pure { id := ← readUleb, name := ← readString,
         fields := ← readList (do pure ((← readString), (← readKind))), partitioned := ← readFlag }

def readField (strings : List (List UInt8)) : FieldKind → Decoder Field
  | .entity => do pure (.entity (← readUleb))
  | .entities => do pure (.entities (← readList readUleb))
  | .i32 => do pure (.integer (← readSleb))
  | .u8 | .u32 | .u64 => do pure (.integer (← readUleb))
  | .bytes => do
    let n ← readUleb
    match strings[n]? with
    | some bs => pure (.bytes bs)
    | none => throw s!"there is no string {n}"

def readPayload (strings : List (List UInt8)) : List (String × FieldKind) → Decoder (List Field)
  | [] => pure []
  | (_, kind) :: rest => do pure ((← readField strings kind) :: (← readPayload strings rest))

def readKey (previous : Key) : Decoder Key := do
  let gap ← readUleb
  if gap == 0 then pure { component := ← readUleb, partition := ← readUleb, entity := ← readUleb }
  else pure { previous with entity := previous.entity + gap }

def readRows (schema : Schema) (strings : List (List UInt8)) : Nat → Key → Decoder (List (Key × List Field))
  | 0, _ => pure []
  | count + 1, previous => do
    let key ← readKey previous
    unless compare previous key == .lt do throw "the rows are not in order"
    match schema.component? key.component with
    | none => throw s!"there is no component {key.component}"
    | some c =>
      let payload ← readPayload strings c.fields
      pure ((key, payload) :: (← readRows schema strings count key))

/-- **[EC-Read] Reading a store checks it.**

What is read is well formed (`[EC-WellFormed]`), so a program that has read a file need not check it again, and a damaged or hostile file is refused with an error rather than believed.
A store that was written reads back equal (`[EC-RoundTrip]`). -/
def readStore : Decoder Store := do
  let schema ← readList readComponent
  let made ← readUleb
  let strings ← readList (readList readByte)
  let rows ← readRows schema strings (← readUleb) Key.first
  let s : Store := { schema, made, table := .ofList rows }
  if s.wellFormed then pure s else throw "the store is not well formed"

namespace Example

def bytes : Option ByteArray := store.map fun s => ⟨(encodeStore s).toArray⟩

#guard (bytes.bind fun b => (readStore.exec b).toOption) == store
-- The schema takes 45 bytes; three entities with five payloads, 30.
#guard bytes.map (·.size) == some 75 && (encodeList encodeComponent schema).length == 45
-- Cut anywhere, it is refused.
#guard bytes.all fun b => (List.range b.size).all fun n => (readStore.exec (b.extract 0 n)).toOption.isNone
-- An entity the store never made is refused.
#guard ((readStore.exec ⟨(encodeStore { schema, made := 1, table := (∅ : Std.ExtTreeMap Key (List Field)).insert ⟨2, 0, 1⟩ [.entity 7] }).toArray⟩).toOption).isNone

end Example

end Ecrs
