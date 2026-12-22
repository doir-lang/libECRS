import EcrsSpecification.«00_Store»

/-!
# Changes

Work that runs at the same time as other work reads one store and does not write to it.
It gives back its *changes*, which are plain data, and they are applied afterwards, one piece of work after another.
So the store never has two writers, and what a piece of work reads does not depend on what else is running.

This follows the mutations of [Core ECS](https://doi.org/10.1145/3763050), whose influence is `Changes.footprint` here.
Systems, and the schedules that order them, are left to the programs that use a store.
-/

namespace Ecrs

/-- One change to a store: what is at `key` afterwards, where `none` is nothing. -/
structure Change where
  key : Key
  value : Option (List Field)
  deriving DecidableEq, Repr

/-- **[EC-Changes] What a piece of work did**: how many entities it made, and its changes, in order.

It read a store that had made `base` entities, so the ones it made itself are the numbers after `base`. -/
structure Changes where
  base : Nat
  made : Nat := 0
  steps : List Change := []
  deriving DecidableEq, Repr

/-- Where a piece of work writes. -/
def Changes.footprint (c : Changes) : List Key := c.steps.map (·.key)

def Store.step (s : Store) (c : Change) : Option Store :=
  match c.value with
  | some payload => s.set c.key.component c.key.entity payload c.key.partition
  | none => some (s.remove c.key.component c.key.entity c.key.partition)

/-- An entity's number once `extra` more entities were made after `base`: the first `base` keep theirs. -/
def rebase (base extra : Nat) (e : Entity) : Entity := if e ≤ base then e else e + extra

def Field.rebase (base extra : Nat) : Field → Field
  | .entity e => .entity (Ecrs.rebase base extra e)
  | .entities es => .entities (es.map (Ecrs.rebase base extra))
  | f => f

def Change.rebase (base extra : Nat) (c : Change) : Change :=
  { key := { c.key with entity := Ecrs.rebase base extra c.key.entity }, value := c.value.map (·.map (Field.rebase base extra)) }

/-- **[EC-Apply] Changes are applied to the store they were made from, or to a later one.**

The entities the work made are numbered after every entity the store has by now, and its changes follow them.
Two pieces of work that each made an entity therefore get different ones, numbered in the order their changes are applied; a program that fixes that order gets the same numbers however the work was scheduled.
Work that made no entities and wrote to different places may be applied in any order (`[EC-AnyOrder]`).
A change the store does not accept refuses all of them. -/
def Store.apply (s : Store) (c : Changes) : Option Store :=
  if s.made < c.base || s.made + c.made ≥ entityCapacity then none
  else (c.steps.map (Change.rebase c.base (s.made - c.base))).foldlM Store.step { s with made := s.made + c.made }

namespace Example

/-- Two workers read `store`, which has 3 entities, and each adds a child to `root`: both number it 4. -/
def child (name : String) : Changes :=
  { base := 3, made := 1, steps := [⟨⟨1, 0, 4⟩, text name⟩, ⟨⟨2, 0, 4⟩, some [.entity 1]⟩] }

#guard ((store.bind (·.apply (child "first"))).bind (·.apply (child "second"))).any fun s =>
  s.wellFormed && s.holders 2 == [2, 3, 4, 5] && s.get? 1 4 == some (text "first") && s.get? 1 5 == some (text "second")
-- Changes made from a store that is further along than this one are refused.
#guard (store.bind (·.apply { base := 9 })).isNone

end Example

end Ecrs
