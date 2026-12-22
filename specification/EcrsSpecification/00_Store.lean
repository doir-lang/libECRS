import Std.Data.ExtTreeMap

/-!
# The Store

An entity store keeps everything a program knows in one shape: *entities*, which are only numbers, and *components*, which are plain data attached to them.
A *relation* is a component that holds entities, so a tree, a graph or a type is stored the same way as a name or a position.

This module says what a store **means**, not how one is built.
A store is a finite map from a component and an entity to a payload, together with the schema that says what each component holds.
Pages, pools, handles and memory layout belong to an implementation; it is correct when every operation gives what the map gives.
This is the state of [Core ECS](https://doi.org/10.1145/3763050), a formal model of the entity-component-system pattern, with a schema, partitions and an order added.
-/

namespace Ecrs

/-! ## Entities and payloads -/

/-- **[EC-Entity] An entity is a number.**

A store numbers its entities from 1 in the order it makes them; 0 is no entity.
An entity has nothing of its own: all there is to know about it is its components.
Its number is never given to another entity of the same store, even after every component is removed from it, so an old number never comes to mean something new.
A number fits 32 bits. -/
abbrev Entity := Nat

/-- One more than the largest number an entity can have. -/
def entityCapacity : Nat := 2 ^ 32

/-- The kind of one field of a component.
`entity` may be 0, for none, and `entities` is an ordered list; both are what makes a component a relation. -/
inductive FieldKind where
  | entity | entities | u8 | u32 | i32 | u64 | bytes
  deriving DecidableEq, Repr

/-- The value of one field. -/
inductive Field where
  | entity (e : Entity)
  | entities (es : List Entity)
  | integer (i : Int)
  | bytes (bs : List UInt8)
  deriving DecidableEq, Repr

/-- The entities a field holds. -/
def Field.references : Field → List Entity
  | .entity e => [e]
  | .entities es => es
  | _ => []

/-- Whether a value is one of its kind. -/
def Field.fits : FieldKind → Field → Bool
  | .entity, .entity _ | .entities, .entities _ | .bytes, .bytes _ => true
  | .u8, .integer i => 0 ≤ i && i < 2 ^ 8
  | .u32, .integer i => 0 ≤ i && i < 2 ^ 32
  | .u64, .integer i => 0 ≤ i && i < 2 ^ 64
  | .i32, .integer i => -2 ^ 31 ≤ i && i < 2 ^ 31
  | _, _ => false

/-! ## Schemas -/

/-- **[EC-Component] A component is a number, a name and fields.**

Its payload is plain data: integers, bytes and entities, and nothing that owns memory or points into it, so any component can be copied, compared, hashed and written to a file from its declaration alone.
The number is how a store refers to it, and the name is how two stores agree on it (`[EC-Append]`).

A `partitioned` component has a separate payload for each *partition*, a number the program chooses: a compiler that builds for two targets at once keeps each target's sizes in a partition of its own.
Any other component is only in partition 0. -/
structure Component where
  id : Nat
  name : String
  fields : List (String × FieldKind)
  partitioned : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev Schema := List Component

/-- The first number given to a component by registering it.
The numbers below it are the program's own, which it fixes so that every file it writes agrees on them. -/
def Schema.firstRegistered : Nat := 64

def Schema.component? (schema : Schema) (id : Nat) : Option Component := schema.find? (·.id == id)

def Schema.named? (schema : Schema) (name : String) : Option Component := schema.find? (·.name == name)

/-- **[EC-Schema]** A schema's components have distinct numbers, none of them 0, and distinct names. -/
def Schema.valid (schema : Schema) : Bool :=
  (schema.map (·.id)).Nodup && (schema.map (·.name)).Nodup && schema.all (·.id != 0)

/-- The number the next registered component gets. -/
def Schema.nextId (schema : Schema) : Nat := schema.foldl (fun next c => max next (c.id + 1)) firstRegistered

/-! ## Stores -/

/-- Where a payload is: whose, of which component, in which partition. -/
structure Key where
  component : Nat
  partition : Nat
  entity : Entity
  deriving DecidableEq, Repr

/-- **[EC-Order] A store is in order**: by component, then partition, then entity.
So going through a component's entities goes in the order they were made, on every engine, whatever order the components were attached in. -/
instance : Ord Key :=
  ⟨compareLex (compareOn (·.component)) (compareLex (compareOn (·.partition)) (compareOn (·.entity)))⟩

instance : Std.TransOrd Key := inferInstanceAs <| Std.TransCmp (compareLex _ _)

instance : Std.LawfulEqOrd Key where
  eq_of_compare {a b} h := by
    obtain ⟨c, p, e⟩ := a
    obtain ⟨c', p', e'⟩ := b
    simp only [compare, compareLex, compareOn, Ordering.then_eq_eq] at h
    exact Key.mk.injEq .. ▸ ⟨Std.LawfulEqOrd.eq_of_compare h.1, Std.LawfulEqOrd.eq_of_compare h.2.1, Std.LawfulEqOrd.eq_of_compare h.2.2⟩

/-- **[EC-Store] A store is a finite map from keys to payloads**, with its schema and how many entities it has made.

Two stores are equal exactly when they hold the same facts, so equality says nothing about the order of the calls that built them. -/
structure Store where
  schema : Schema := []
  made : Nat := 0
  table : Std.ExtTreeMap Key (List Field) := ∅
  deriving DecidableEq

/-- Whether `payload` may be at `key`.

- The entity has been made.
- The component is in the schema, and its partition is 0 unless it is partitioned.
- There is one value for each field, of its kind.
- Every entity the payload holds has been made, or is 0. -/
def Store.accepts (s : Store) (key : Key) (payload : List Field) : Bool :=
  key.entity != 0 && key.entity ≤ s.made && payload.all (·.references.all (· ≤ s.made)) &&
  match s.schema.component? key.component with
  | some c => (c.partitioned || key.partition == 0) && c.fields.length == payload.length &&
      (c.fields.zip payload).all fun (field, value) => value.fits field.2
  | none => false

/-- **[EC-WellFormed]** A store is well formed when its schema is valid, its entities fit their numbers and every payload is one its component accepts.
The operations below keep it so. -/
def Store.wellFormed (s : Store) : Bool :=
  s.schema.valid && s.made < entityCapacity && s.table.toList.all fun (key, payload) => s.accepts key payload

/-! ## Operations -/

/-- Make an entity, unless every number has been given. -/
def Store.create (s : Store) : Option (Entity × Store) :=
  if s.made + 1 < entityCapacity then some (s.made + 1, { s with made := s.made + 1 }) else none

/-- Add a component to the schema under the next number, unless its name is taken. -/
def Store.register (s : Store) (name : String) (fields : List (String × FieldKind)) (partitioned := false) :
    Option (Nat × Store) :=
  if (s.schema.named? name).isSome then none
  else
    let id := s.schema.nextId
    some (id, { s with schema := s.schema ++ [{ id, name, fields, partitioned }] })

/-- What an entity has for a component, if anything. -/
def Store.get? (s : Store) (component : Nat) (e : Entity) (partition := 0) : Option (List Field) :=
  s.table[Key.mk component partition e]?

/-- Attach a component to an entity, or replace the one it has.
Refuses a payload the component does not accept. -/
def Store.set (s : Store) (component : Nat) (e : Entity) (payload : List Field) (partition := 0) : Option Store :=
  let key := Key.mk component partition e
  if s.accepts key payload then some { s with table := s.table.insert key payload } else none

/-- Remove a component from an entity; removing one it does not have changes nothing. -/
def Store.remove (s : Store) (component : Nat) (e : Entity) (partition := 0) : Store :=
  { s with table := s.table.erase (Key.mk component partition e) }

/-- Remove everything an entity has.
Payloads that hold the entity still do, and find nothing there. -/
def Store.clear (s : Store) (e : Entity) : Store :=
  { s with table := s.table.filter fun key _ => key.entity != e }

/-- The entities that have a component, in the order they were made (`[EC-Order]`). -/
def Store.holders (s : Store) (component : Nat) (partition := 0) : List Entity :=
  s.table.toList.filterMap fun (key, _) =>
    if key.component == component && key.partition == partition then some key.entity else none

/-- The entities whose component holds `e`: a relation followed backwards. -/
def Store.referring (s : Store) (component : Nat) (e : Entity) (partition := 0) : List Entity :=
  (s.holders component partition).filter fun holder =>
    ((s.get? component holder partition).getD []).any (·.references.contains e)

/-! ## Bringing one store into another -/

/-- The schema with the components of another added: one of a name it already has must be declared the same, and any other is registered. -/
def Schema.adopt (mine : Schema) : Schema → Except String Schema
  | [] => pure mine
  | c :: rest =>
    match mine.named? c.name with
    | some m =>
      if m.fields == c.fields && m.partitioned == c.partitioned then mine.adopt rest
      else throw s!"the component `{c.name}` is declared in two ways"
    | none => (mine ++ [{ c with id := mine.nextId }]).adopt rest

/-- The number in `mine` of the component `theirs` numbers `id`: the one of the same name. -/
def Schema.translate (mine theirs : Schema) (id : Nat) : Nat :=
  ((theirs.component? id).bind fun c => (mine.named? c.name).map (·.id)).getD 0

/-- An entity's number after `made` entities, where 0 stays none. -/
def shift (made : Nat) (e : Entity) : Entity := if e == 0 then 0 else e + made

def Field.shift (made : Nat) : Field → Field
  | .entity e => .entity (Ecrs.shift made e)
  | .entities es => .entities (es.map (Ecrs.shift made))
  | f => f

/-- **[EC-Append] Bringing a store into another renumbers it.**

The second store's entities follow the first's, in the same order, and every entity its payloads hold is renumbered with them; the first store's keep their numbers.
Components are matched by name, not by number, since two programs may have registered the same ones in different orders.
A program that loads a file loads it into its own store this way. -/
def Store.append (s other : Store) : Except String Store := do
  let schema ← s.schema.adopt other.schema
  if s.made + other.made ≥ entityCapacity then throw "the two stores have too many entities for one"
  let rows := other.table.toList.map fun (key, payload) =>
    (Key.mk (schema.translate other.schema key.component) key.partition (shift s.made key.entity),
      payload.map (Field.shift s.made))
  pure { schema, made := s.made + other.made, table := s.table.insertMany rows }

/-! ## An example -/

namespace Example

/-- Two components of a syntax tree: a name, and the entity a node is in. -/
def schema : Schema :=
  [{ id := 1, name := "name", fields := [("text", .bytes)] },
   { id := 2, name := "parent", fields := [("node", .entity)] },
   { id := 3, name := "size", fields := [("bits", .u64)], partitioned := true }]

def text (s : String) : List Field := [.bytes s.toUTF8.data.toList]

/-- `root` holds `left` and `right`; the size of `right` differs between two targets. -/
def store : Option Store := do
  let (root, s) ← Store.create { schema }
  let (left, s) ← s.create
  let (right, s) ← s.create
  let s ← s.set 1 root (text "root")
  -- Attached in the other order, and still gone through in the order they were made.
  let s ← s.set 2 right [.entity root]
  let s ← s.set 2 left [.entity root]
  let s ← s.set 3 right [.integer 32]
  s.set 3 right [.integer 64] (partition := 1)

#guard store.any (·.wellFormed)
#guard store.map (·.holders 2) == some [2, 3]
#guard store.map (·.referring 2 1) == some [2, 3]
#guard (store.bind (·.get? 3 3)) == some [.integer 32]
#guard (store.bind (·.get? 3 3 (partition := 1))) == some [.integer 64]
#guard (store.map (·.clear 3)).map (·.holders 2) == some [2]
-- Refused: a payload of another kind, an entity not made, a holder that is no entity, a partition `parent` does not have.
#guard store.all fun s => (s.set 2 1 [.integer 1]).isNone && (s.set 2 1 [.entity 9]).isNone &&
  (s.set 2 0 [.entity 1]).isNone && (s.set 2 1 [.entity 0] (partition := 1)).isNone
-- Two of one store: the second's entities are 4 to 6, and its relations follow.
#guard ((do (← store).append (← store) |>.toOption) : Option Store).any fun s =>
  s.wellFormed && s.holders 2 == [2, 3, 5, 6] && s.referring 2 4 == [5, 6] && s.schema == schema
-- A store whose components were numbered differently finds them by name.
#guard (store.bind fun s => ({ schema := [{ id := 70, name := "name", fields := [("text", .bytes)] }] } : Store).append s |>.toOption).any
  fun s => s.wellFormed && s.get? 70 1 == some (text "root") && s.schema.map (·.id) == [70, 71, 72]

end Example

end Ecrs
