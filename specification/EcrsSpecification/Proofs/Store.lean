import EcrsSpecification.«01_Changes»

/-!
# The Store's Laws

The operations of `00_Store` do what a map's do, keep a store well formed, and go in order; and changes that write to different places commute.
-/

namespace Ecrs
open Std

theorem ne_eq_compare {a b : Key} : (compare a b = .eq) ↔ a = b := LawfulEqOrd.compare_eq_iff_eq

/-! ## Reading what was written -/

/-- **[EC-Set] Attaching a component changes what that entity has for it**, in that partition, and nothing else. -/
theorem Store.get_set {s after : Store} {component : Nat} {e : Entity} {payload : List Field} {partition : Nat}
    (h : s.set component e payload partition = some after) (component' : Nat) (e' : Entity) (partition' : Nat) :
    after.get? component' e' partition' =
      if Key.mk component partition e = Key.mk component' partition' e' then some payload
      else s.get? component' e' partition' := by
  simp only [Store.set] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  simp only [Store.get?, ExtTreeMap.getElem?_insert, ne_eq_compare]

/-- **[EC-Remove] Removing a component leaves nothing in its place**, and everything else as it was. -/
theorem Store.get_remove (s : Store) (component component' : Nat) (e e' : Entity) (partition partition' : Nat) :
    (s.remove component e partition).get? component' e' partition' =
      if Key.mk component partition e = Key.mk component' partition' e' then none
      else s.get? component' e' partition' := by
  simp only [Store.get?, Store.remove, ExtTreeMap.getElem?_erase, ne_eq_compare]

/-- **[EC-Holders] The holders of a component are the entities that have it**, each once, in the order they were made. -/
theorem Store.mem_holders (s : Store) (component partition : Nat) (e : Entity) :
    e ∈ s.holders component partition ↔ (s.get? component e partition).isSome := by
  simp only [Store.holders, List.mem_filterMap, Prod.exists, Store.get?, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨c, p, e'⟩, payload, hmem, hkey⟩
    split at hkey <;> simp only [Option.some.injEq, reduceCtorEq] at hkey
    rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hkey
    exact ⟨payload, ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hmem⟩
  · rintro ⟨payload, h⟩
    exact ⟨_, payload, ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h, by simp⟩

theorem Store.holders_ordered (s : Store) (component partition : Nat) :
    (s.holders component partition).Pairwise (· < ·) := by
  unfold Store.holders
  refine List.Pairwise.filterMap _ ?_ (ExtTreeMap.ordered_keys_toList (t := s.table))
  rintro ⟨⟨c, p, e⟩, _⟩ ⟨⟨c', p', e'⟩, _⟩ hlt a ha b hb
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at ha hb
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ha
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
  change (compare c' c').then ((compare p' p').then (compare e e')) = .lt at hlt
  simpa [Nat.compare_eq_lt] using hlt

/-! ## Well-formed stores -/

/-- What well-formedness says of each payload, by its key. -/
theorem Store.wellFormed_iff (s : Store) : s.wellFormed = true ↔
    s.schema.valid = true ∧ s.made < entityCapacity ∧
      ∀ (key : Key) (payload : List Field), s.table[key]? = some payload → s.accepts key payload = true := by
  simp only [Store.wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall, and_assoc,
    ExtTreeMap.mem_toList_iff_getElem?_eq_some]

/-- A payload a store accepts, it still accepts once it has made more entities. -/
theorem Store.accepts_mono {s after : Store} (hschema : after.schema = s.schema) (hmade : s.made ≤ after.made)
    {key : Key} {payload : List Field} (h : s.accepts key payload = true) : after.accepts key payload = true := by
  simp only [Store.accepts, hschema, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1, Nat.le_trans h.1.1.2 hmade⟩, fun f hf e he => Nat.le_trans (h.1.2 f hf e he) hmade⟩, h.2⟩

/-- **[EC-Preserve] Every operation keeps a store well formed.**

Making an entity, attaching, removing, clearing and applying changes are here; registering a component and appending a store are in `Proofs/Append`. -/
theorem Store.wellFormed_create {s after : Store} {e : Entity} (hs : s.wellFormed = true)
    (h : s.create = some (e, after)) : after.wellFormed = true := by
  simp only [Store.create] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨-, rfl⟩ := h
  rw [Store.wellFormed_iff] at hs ⊢
  exact ⟨hs.1, by assumption, fun key payload hk =>
    Store.accepts_mono (s := s) (after := { s with made := s.made + 1 }) rfl (Nat.le_succ s.made) (hs.2.2 key payload hk)⟩

theorem Store.wellFormed_set {s after : Store} {component : Nat} {e : Entity} {payload : List Field} {partition : Nat}
    (hs : s.wellFormed = true) (h : s.set component e payload partition = some after) : after.wellFormed = true := by
  simp only [Store.set] at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  rename_i haccepts
  subst h
  rw [Store.wellFormed_iff] at hs ⊢
  refine ⟨hs.1, hs.2.1, fun key found hk => ?_⟩
  simp only [ExtTreeMap.getElem?_insert, ne_eq_compare] at hk
  split at hk
  · rename_i heq
    simp only [Option.some.injEq] at hk
    subst hk; subst heq; exact haccepts
  · exact hs.2.2 key found hk

theorem Store.wellFormed_remove {s : Store} (component : Nat) (e : Entity) (partition : Nat) (hs : s.wellFormed = true) :
    (s.remove component e partition).wellFormed = true := by
  rw [Store.wellFormed_iff] at hs ⊢
  refine ⟨hs.1, hs.2.1, fun key found hk => ?_⟩
  simp only [Store.remove, ExtTreeMap.getElem?_erase] at hk
  split at hk
  · cases hk
  · exact hs.2.2 key found hk

theorem Store.wellFormed_clear {s : Store} (e : Entity) (hs : s.wellFormed = true) : (s.clear e).wellFormed = true := by
  rw [Store.wellFormed_iff] at hs ⊢
  refine ⟨hs.1, hs.2.1, fun key found hk => ?_⟩
  simp only [Store.clear, ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff] at hk
  exact hs.2.2 key found hk.1

/-- Applying changes keeps a store well formed. -/
theorem Store.wellFormed_apply {s after : Store} {c : Changes} (hs : s.wellFormed = true) (h : s.apply c = some after) :
    after.wellFormed = true := by
  have steps : ∀ (l : List Change) (s : Store), s.wellFormed = true → l.foldlM Store.step s = some after →
      after.wellFormed = true := by
    intro l
    induction l with
    | nil => intro s hs h; cases h; exact hs
    | cons d rest ih =>
      intro s hs h
      rw [List.foldlM_cons] at h
      obtain ⟨next, hnext, h⟩ := Option.bind_eq_some_iff.mp h
      refine ih next ?_ h
      simp only [Store.step] at hnext
      split at hnext
      · exact Store.wellFormed_set hs hnext
      · cases hnext; exact Store.wellFormed_remove _ _ _ hs
  simp only [Store.apply] at h
  split at h
  · cases h
  · rename_i hroom
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hroom
    refine steps _ _ ?_ h
    rw [Store.wellFormed_iff] at hs ⊢
    exact ⟨hs.1, hroom.2, fun key payload hk => Store.accepts_mono (s := s) (after := { s with made := s.made + c.made })
      rfl (Nat.le_add_right _ _) (hs.2.2 key payload hk)⟩

/-! ## Changes in any order -/

/-- A step writes one place, if the store accepts what it writes there. -/
theorem Store.step_eq (s : Store) (c : Change) : s.step c =
    if c.value.all (s.accepts c.key) then
      some { s with table := match c.value with
        | some payload => s.table.insert c.key payload
        | none => s.table.erase c.key }
    else none := by
  obtain ⟨key, _ | payload⟩ := c <;> simp [Store.step, Store.set, Store.remove]

/-- Two steps at different places, in either order. -/
theorem Store.step_comm (s : Store) {a b : Change} (h : a.key ≠ b.key) :
    (s.step a).bind (·.step b) = (s.step b).bind (·.step a) := by
  have hab : ∀ key, a.key = key → b.key = key → False := fun _ ha hb => h (ha.trans hb.symm)
  simp only [Store.step_eq]
  by_cases ha : a.value.all (s.accepts a.key) = true <;> by_cases hb : b.value.all (s.accepts b.key) = true
  all_goals simp only [ha, hb, ite_true, ite_false, Option.bind_some, Option.bind_none, Bool.false_eq_true]
  · rw [ite_eq_left (by exact hb), ite_eq_left (by exact ha)]
    congr 2
    apply ExtTreeMap.ext_getElem?
    intro key
    have := hab key
    obtain ⟨ka, _ | pa⟩ := a <;> obtain ⟨kb, _ | pb⟩ := b <;>
      simp only [ExtTreeMap.getElem?_insert, ExtTreeMap.getElem?_erase, ne_eq_compare] <;> grind
  · exact ite_eq_right (by exact hb)
  · exact (ite_eq_right (by exact ha)).symm

def Store.run (s : Store) (steps : List Change) : Option Store := steps.foldlM Store.step s

theorem Store.run_cons (s : Store) (c : Change) (steps : List Change) :
    s.run (c :: steps) = (s.step c).bind (·.run steps) := rfl

theorem Store.step_run_comm (c : Change) : ∀ (steps : List Change) (s : Store), (∀ b ∈ steps, c.key ≠ b.key) →
    (s.step c).bind (·.run steps) = (s.run steps).bind (·.step c)
  | [], s, _ => by cases h : s.step c <;> simp [Store.run, h]
  | b :: steps, s, h => by
    simp only [Store.run_cons]
    rw [← Option.bind_assoc, Store.step_comm s (h b List.mem_cons_self), Option.bind_assoc, Option.bind_assoc]
    exact Option.bind_congr fun t _ => Store.step_run_comm c steps t fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem Store.run_comm : ∀ (a b : List Change) (s : Store), (∀ x ∈ a, ∀ y ∈ b, x.key ≠ y.key) →
    (s.run a).bind (·.run b) = (s.run b).bind (·.run a)
  | [], b, s, _ => by cases h : s.run b <;> simp [Store.run] at h ⊢ <;> exact h
  | c :: a, b, s, h => by
    simp only [Store.run_cons]
    rw [Option.bind_assoc, Option.bind_congr fun t _ => Store.run_comm a b t fun x hx => h x (List.mem_cons_of_mem _ hx),
      ← Option.bind_assoc, Store.step_run_comm c b s (h c List.mem_cons_self), Option.bind_assoc]

theorem rebase_zero (base : Nat) (e : Entity) : rebase base 0 e = e := by simp [rebase]

theorem Change.rebase_zero (base : Nat) (c : Change) : c.rebase base 0 = c := by
  have hfield : Field.rebase base 0 = id := by
    funext f
    cases f <;> simp [Field.rebase, Ecrs.rebase_zero, show Ecrs.rebase base 0 = id from funext (Ecrs.rebase_zero base)]
  simp [Change.rebase, Ecrs.rebase_zero, hfield]

/-- Applying work that made no entities, to the store it read. -/
theorem Store.apply_eq (s : Store) {c : Changes} (hbase : c.base = s.made) (hmade : c.made = 0)
    (hs : s.made < entityCapacity) : s.apply c = s.run c.steps := by
  unfold Store.apply
  rw [ite_eq_right (by simp [hbase, hmade]; exact hs), hbase, hmade, Nat.sub_self,
    show Change.rebase s.made 0 = id from funext (Change.rebase_zero _), List.map_id]
  rfl

theorem Store.run_made {s after : Store} : ∀ {steps : List Change}, s.run steps = some after → after.made = s.made := by
  intro steps
  induction steps generalizing s with
  | nil => intro h; cases h; rfl
  | cons c rest ih =>
    intro h
    rw [Store.run_cons, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    rw [Store.step_eq] at ht
    split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
    rw [ih h, ← ht]

/-- **[EC-AnyOrder] Work done at the same time can be applied in any order.**

When several pieces of work read the same store, made no entities and wrote to different places, applying them in any order gives the same store, or is refused in every order.
This is Theorem 4.5 of [Core ECS](https://doi.org/10.1145/3763050), by its Lemma 4.6, for the changes of one round of work. -/
theorem Store.apply_perm {works works' : List Changes} (horder : works.Perm works')
    (hapart : works.Pairwise fun a b => ∀ x ∈ a.footprint, x ∉ b.footprint) :
    ∀ s : Store, s.made < entityCapacity → (∀ c ∈ works, c.base = s.made ∧ c.made = 0) →
      works.foldlM Store.apply s = works'.foldlM Store.apply s := by
  induction horder with
  | nil => intros; rfl
  | cons c _ ih =>
    intro s hs hread
    simp only [List.foldlM_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hapart hread ⊢
    refine Option.bind_congr fun t ht => ?_
    rw [Store.apply_eq s hread.1.1 hread.1.2 hs] at ht
    have hmade := Store.run_made ht
    exact ih hapart.2 t (hmade ▸ hs) (hmade ▸ hread.2)
  | swap a b rest =>
    intro s hs hread
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hapart hread
    have two (x y : Changes) (hx : x.base = s.made ∧ x.made = 0) (hy : y.base = s.made ∧ y.made = 0) :
        (s.apply x).bind (·.apply y) = (s.run x.steps).bind (·.run y.steps) := by
      rw [Store.apply_eq s hx.1 hx.2 hs]
      refine Option.bind_congr fun t ht => ?_
      have hmade := Store.run_made ht
      exact Store.apply_eq t (hy.1.trans hmade.symm) hy.2 (hmade ▸ hs)
    simp only [List.foldlM_cons, Option.bind_eq_bind]
    rw [← Option.bind_assoc, ← Option.bind_assoc, two b a hread.1 hread.2.1, two a b hread.2.1 hread.1,
      Store.run_comm]
    intro x hx y hy heq
    exact hapart.1.1 x.key (List.mem_map_of_mem hx) (heq ▸ List.mem_map_of_mem hy)
  | trans h _ ih ih' =>
    intro s hs hread
    have symm : ∀ {a b : Changes}, (∀ x ∈ a.footprint, x ∉ b.footprint) → ∀ x ∈ b.footprint, x ∉ a.footprint :=
      fun hab x hb ha => hab x ha hb
    rw [ih hapart s hs hread]
    exact ih' (h.pairwise hapart symm) s hs fun c hc => hread c (h.mem_iff.mpr hc)

end Ecrs
