import EcrsSpecification.Proofs.Store

/-!
# Appending

Bringing one store into another keeps everything both had (`[EC-Append]`).
-/

namespace Ecrs
open Std

theorem Schema.valid_iff (schema : Schema) : schema.valid = true ↔
    (schema.map (·.id)).Nodup ∧ (schema.map (·.name)).Nodup ∧ ∀ c ∈ schema, c.id ≠ 0 := by
  simp [Schema.valid, and_assoc]

/-- In a list whose elements differ under `f`, looking one up by `f` finds it. -/
theorem find?_of_nodup {α β : Type} [BEq β] [LawfulBEq β] (f : α → β) {x : α} : ∀ {l : List α}, (l.map f).Nodup → x ∈ l →
    l.find? (f · == f x) = some x
  | y :: rest, hnodup, hx => by
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup hx
    rcases hx with rfl | hx
    · simp
    · have hne : ¬ f y = f x := fun h => hnodup.1 (h ▸ List.mem_map_of_mem hx)
      simp [hne, find?_of_nodup f hnodup.2 hx]

theorem Schema.component_of_mem {schema : Schema} (h : schema.valid = true) {c : Component} (hc : c ∈ schema) :
    schema.component? c.id = some c := find?_of_nodup _ ((Schema.valid_iff _).mp h).1 hc

theorem Schema.mem_of_component {schema : Schema} {id : Nat} {c : Component} (h : schema.component? id = some c) :
    c ∈ schema ∧ c.id = id := ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem Schema.id_lt_nextId (schema : Schema) {c : Component} (hc : c ∈ schema) : c.id < schema.nextId := by
  have grow : ∀ (l : Schema) (start : Nat), start ≤ l.foldl (fun next c => max next (c.id + 1)) start ∧
      ∀ c ∈ l, c.id < l.foldl (fun next c => max next (c.id + 1)) start := by
    intro l
    induction l with
    | nil => simp
    | cons d rest ih =>
      intro start
      have := ih (max start (d.id + 1))
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, by omega, this.2⟩
  exact (grow schema _).2 c hc

theorem Schema.firstRegistered_le_nextId (schema : Schema) : firstRegistered ≤ schema.nextId := by
  have grow : ∀ (l : Schema) (start : Nat), start ≤ l.foldl (fun next c => max next (c.id + 1)) start := by
    intro l
    induction l with
    | nil => exact Nat.le_refl
    | cons c rest ih => exact fun start => Nat.le_trans (Nat.le_max_left _ _) (ih _)
  exact grow schema _

/-- A component of a new name, under the next number, keeps a schema valid. -/
theorem Schema.valid_add {mine : Schema} {d : Component} (hv : mine.valid = true) (hfresh : ∀ c ∈ mine, c.name ≠ d.name) :
    Schema.valid (mine ++ [{ d with id := mine.nextId }]) = true := by
  rw [Schema.valid_iff] at hv ⊢
  simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons, List.mem_append,
    List.mem_map, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, true_and]
  have hid := fun c hc => Schema.id_lt_nextId mine (c := c) hc
  refine ⟨⟨hv.1, ?_⟩, ⟨hv.2.1, ?_⟩, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ _ rfl; exact Nat.ne_of_lt (hid c hc)
  · rintro _ ⟨c, hc, rfl⟩ _ rfl; exact hfresh c hc
  · rintro c (hc | rfl)
    · exact hv.2.2 c hc
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) (Schema.firstRegistered_le_nextId mine))

/-- Adopting keeps a schema valid and its components, and gives each adopted one a counterpart of its name and shape. -/
theorem Schema.adopt_spec : ∀ {theirs mine out : Schema}, mine.valid = true → mine.adopt theirs = .ok out →
    out.valid = true ∧ (∀ c ∈ mine, c ∈ out) ∧
      ∀ c ∈ theirs, ∃ m ∈ out, m.name = c.name ∧ m.fields = c.fields ∧ m.partitioned = c.partitioned
  | [], mine, out, hv, h => by cases h; exact ⟨hv, fun _ hc => hc, by simp⟩
  | d :: rest, mine, out, hv, h => by
    simp only [Schema.adopt] at h
    split at h
    · rename_i m hm
      split at h
      · rename_i hsame
        simp only [Bool.and_eq_true, beq_iff_eq] at hsame
        obtain ⟨hout, hmine, htheirs⟩ := Schema.adopt_spec hv h
        have hname : m.name = d.name := by simpa using List.find?_some hm
        exact ⟨hout, hmine, List.forall_mem_cons.mpr
          ⟨⟨m, hmine m (List.mem_of_find?_eq_some hm), hname, hsame.1, hsame.2⟩, htheirs⟩⟩
      · cases h
    · rename_i hnone
      have hfresh : ∀ c ∈ mine, c.name ≠ d.name := by simpa [Schema.named?] using hnone
      have hv' := Schema.valid_add hv hfresh
      obtain ⟨hout, hmine, htheirs⟩ := Schema.adopt_spec hv' h
      exact ⟨hout, fun c hc => hmine c (List.mem_append_left _ hc), List.forall_mem_cons.mpr
        ⟨⟨_, hmine _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), rfl, rfl, rfl⟩, htheirs⟩⟩

/-- The counterpart of a component: the one its number translates to. -/
theorem Schema.translate_spec {theirs mine out : Schema} (hmine : mine.valid = true)
    (h : mine.adopt theirs = .ok out) {id : Nat} {c : Component} (hc : theirs.component? id = some c) :
    ∃ m, out.component? (out.translate theirs id) = some m ∧ m.name = c.name ∧ m.fields = c.fields ∧
      m.partitioned = c.partitioned := by
  obtain ⟨hout, -, hall⟩ := Schema.adopt_spec hmine h
  obtain ⟨m, hm, hname, hfields, hpart⟩ := hall c (Schema.mem_of_component hc).1
  have hfind : out.named? c.name = some m := hname ▸ find?_of_nodup _ ((Schema.valid_iff _).mp hout).2.1 hm
  refine ⟨m, ?_, hname, hfields, hpart⟩
  simp only [Schema.translate, hc, Option.bind_some, hfind, Option.map_some, Option.getD_some]
  exact Schema.component_of_mem hout hm

theorem shift_inj {made : Nat} {a b : Entity} (h : shift made a = shift made b) : a = b := by
  simp only [shift, beq_iff_eq] at h
  grind

/-- Where `append` puts the payload at a key of the other store. -/
def Store.moved (s other : Store) (schema : Schema) (key : Key) : Key :=
  ⟨schema.translate other.schema key.component, key.partition, shift s.made key.entity⟩

/-- What a store accepts, one with more components and entities accepts. -/
theorem Store.accepts_add {s after : Store} (hvalid : after.schema.valid = true) (hkept : ∀ c ∈ s.schema, c ∈ after.schema)
    (hmade : s.made ≤ after.made) {key : Key} {payload : List Field} (h : s.accepts key payload = true) :
    after.accepts key payload = true := by
  have hmore := Store.accepts_mono (s := s) (after := { s with made := after.made }) rfl hmade h
  simp only [Store.accepts, Bool.and_eq_true] at hmore ⊢
  refine ⟨hmore.1, ?_⟩
  have hfits := hmore.2
  split at hfits
  · rename_i c hc
    have hc' := Schema.component_of_mem hvalid (hkept c (Schema.mem_of_component hc).1)
    rw [(Schema.mem_of_component hc).2] at hc'
    simpa only [hc'] using hfits
  · cases hfits

/-- Registering a component keeps a store well formed (`[EC-Preserve]`). -/
theorem Store.wellFormed_register {s after : Store} {name : String} {fields : List (String × FieldKind)} {partitioned : Bool}
    {id : Nat} (hs : s.wellFormed = true) (h : s.register name fields partitioned = some (id, after)) :
    after.wellFormed = true := by
  simp only [Store.register] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  rename_i hnone
  obtain ⟨-, rfl⟩ := h
  rw [Store.wellFormed_iff] at hs ⊢
  have hvalid := Schema.valid_add (d := { id := 0, name, fields, partitioned }) hs.1 (by simpa [Schema.named?] using hnone)
  exact ⟨hvalid, hs.2.1, fun key payload hk =>
    Store.accepts_add (s := s) (after := { s with schema := _ }) hvalid (fun c hc => List.mem_append_left _ hc) (Nat.le_refl _) (hs.2.2 key payload hk)⟩

theorem Field.references_shift (made : Nat) (f : Field) :
    (f.shift made).references = f.references.map (Ecrs.shift made) := by cases f <;> rfl

theorem Field.fits_shift (made : Nat) (kind : FieldKind) (f : Field) : (f.shift made).fits kind = f.fits kind := by
  cases f <;> cases kind <;> rfl

theorem shift_le {made made' : Nat} {e : Entity} (h : e ≤ made') : shift made e ≤ made + made' := by
  simp only [shift]
  split
  · exact Nat.zero_le _
  · exact Nat.add_comm made made' ▸ Nat.add_le_add_right h made

/-- **[EC-Append-Get] Appending loses nothing.**

The result is well formed, has everything the first store had, where it was, and has everything the second had: under the component of the same name, at the shifted entity, with its entities shifted. -/
theorem Store.append_spec {s other after : Store} (hs : s.wellFormed = true) (ho : other.wellFormed = true)
    (h : s.append other = .ok after) :
    after.wellFormed = true ∧
    (∀ (key : Key) (payload : List Field), s.table[key]? = some payload → after.table[key]? = some payload) ∧
    (∀ (key : Key) (payload : List Field), other.table[key]? = some payload →
      after.table[s.moved other after.schema key]? = some (payload.map (Field.shift s.made))) := by
  rw [Store.wellFormed_iff] at hs ho
  simp only [Store.append, bind, Except.bind] at h
  split at h
  · cases h
  rename_i schema hadopt
  split at h
  · cases h
  rename_i hroom
  simp only [pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨hvalid, hkept, -⟩ := Schema.adopt_spec hs.1 hadopt
  have found : ∀ (key : Key) (payload : List Field), other.table[key]? = some payload → ∃ c, other.schema.component? key.component = some c := by
    intro key payload hk
    have := ho.2.2 key payload hk
    simp only [Store.accepts, Bool.and_eq_true] at this
    split at this
    · exact ⟨_, by assumption⟩
    · simp at this
  have hinj : ∀ a b pa pb, other.table[a]? = some pa → other.table[b]? = some pb →
      s.moved other schema a = s.moved other schema b → a = b := by
    rintro ⟨ca, pa, ea⟩ ⟨cb, pb, eb⟩ _ _ ha hb heq
    obtain ⟨x, hx⟩ := found _ _ ha
    obtain ⟨y, hy⟩ := found _ _ hb
    simp only [Store.moved, Key.mk.injEq] at heq hx hy
    obtain ⟨m, hm, hmx, -⟩ := Schema.translate_spec hs.1 hadopt hx
    obtain ⟨n, hn, hny, -⟩ := Schema.translate_spec hs.1 hadopt hy
    rw [heq.1, hn, Option.some.injEq] at hm
    subst hm
    have hxy : x = y := by
      have h1 := find?_of_nodup (·.name) ((Schema.valid_iff _).mp ho.1).2.1 (Schema.mem_of_component hx).1
      have h2 := find?_of_nodup (·.name) ((Schema.valid_iff _).mp ho.1).2.1 (Schema.mem_of_component hy).1
      simp only [← hmx, ← hny] at h1 h2
      exact Option.some.inj (h1.symm.trans h2)
    subst hxy
    simp only [Key.mk.injEq]
    exact ⟨(Schema.mem_of_component hx).2.symm.trans (Schema.mem_of_component hy).2, heq.2.1, shift_inj heq.2.2⟩
  subst h
  have hrow (key : Key) (payload : List Field) (hk : other.table[key]? = some payload) := by
    exact List.mem_map_of_mem (f := fun (row : Key × List Field) =>
      (s.moved other schema row.1, row.2.map (Field.shift s.made))) (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk)
  have hdistinct : ((other.table.toList.map fun (row : Key × List Field) =>
      (s.moved other schema row.1, row.2.map (Field.shift s.made))).Pairwise fun a b => ¬ compare a.1 b.1 = .eq) := by
    rw [List.pairwise_map]
    refine (ExtTreeMap.distinct_keys_toList (t := other.table)).imp_of_mem fun {a b} ha hb hne heq => hne ?_
    rw [ne_eq_compare] at heq ⊢
    exact hinj _ _ _ _ (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp ha) (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hb) heq
  have hmoved (key : Key) (payload : List Field) (hk : other.table[key]? = some payload) :=
    ExtTreeMap.getElem?_insertMany_list_of_mem (t := s.table) (k' := s.moved other schema key)
      (ne_eq_compare.mpr rfl) hdistinct (hrow key payload hk)
  have hown (key : Key) (hk : ∀ k payload, other.table[k]? = some payload → s.moved other schema k ≠ key) :
      (s.table.insertMany (other.table.toList.map fun (row : Key × List Field) =>
        (s.moved other schema row.1, row.2.map (Field.shift s.made))))[key]? = s.table[key]? := by
    refine ExtTreeMap.getElem?_insertMany_list_of_contains_eq_false ?_
    simp only [List.map_map, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, Function.comp_apply, Prod.exists,
      not_exists, not_and, ExtTreeMap.mem_toList_iff_getElem?_eq_some]
    exact fun k payload hmem => hk k payload hmem
  have haccepts (key : Key) (payload : List Field) (hk : s.table[key]? = some payload) : key.entity ≤ s.made := by
    have := hs.2.2 key payload hk
    simp only [Store.accepts, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.2
  refine ⟨?_, fun key payload hk => ?_, hmoved⟩
  · rw [Store.wellFormed_iff]
    refine ⟨hvalid, by simpa using hroom, fun key payload hk => ?_⟩
    by_cases hfrom : ∃ k found, other.table[k]? = some found ∧ s.moved other schema k = key
    · obtain ⟨k, found', hfound, rfl⟩ := hfrom
      obtain rfl := Option.some.inj ((hmoved k found' hfound).symm.trans hk)
      have hacc := ho.2.2 k found' hfound
      obtain ⟨c, hc⟩ := found k found' hfound
      obtain ⟨m, hm, -, hfields, hpart⟩ := Schema.translate_spec hs.1 hadopt hc
      simp only [Store.accepts, Store.moved, hc, hm, hfields, hpart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Field.references_shift, List.length_map,
        bne_iff_ne] at hacc ⊢
      refine ⟨⟨⟨?_, decide_eq_true (shift_le hacc.1.1.2)⟩, fun f hf e he => shift_le (hacc.1.2 f hf e he)⟩, hacc.2.1, ?_⟩
      · have := hacc.1.1.1
        simp only [shift, beq_iff_eq, this, ite_false]
        exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero this) (Nat.le_add_right _ _))
      · intro pair hpair
        rw [List.zip_map_right, List.mem_map] at hpair
        obtain ⟨pair, hpair, rfl⟩ := hpair
        exact (Field.fits_shift _ _ _).trans (hacc.2.2 pair hpair)
    · replace hk := (hown key fun k found' hfound heq => hfrom ⟨k, found', hfound, heq⟩).symm.trans hk
      exact Store.accepts_add (s := s) hvalid hkept (Nat.le_add_right _ _) (hs.2.2 key payload hk)
  · refine (hown key fun k payload' hk' heq => ?_).trans hk
    have hpos := ho.2.2 k payload' hk'
    simp only [Store.accepts, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpos
    have hle := haccepts key payload hk
    rw [← heq] at hle
    simp only [Store.moved, shift, beq_iff_eq, hpos.1.1.1, ite_false] at hle
    exact absurd hle (Nat.not_le_of_gt (Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero hpos.1.1.1)))

end Ecrs
