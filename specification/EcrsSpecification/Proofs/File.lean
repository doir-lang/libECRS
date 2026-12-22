import EcrsSpecification.«03_File»
import EcrsSpecification.Proofs.Bytes
import EcrsSpecification.Proofs.Store

/-!
# Stores Read Back

Every well-formed store reads back from its file as the store it was.
The proof goes from the pieces of the layout (`[EC-Layout]`) to the whole, with `Reads` from `Proofs/Bytes`.
-/

namespace Ecrs

open Std

theorem readKind_reads (kind : FieldKind) : Reads readKind (uleb kind.tag) kind :=
  Reads.bind_last (readUleb_reads _) (by cases kind <;> exact Reads.pure _)

theorem readComponent_reads (c : Component) : Reads readComponent (encodeComponent c) c := by
  unfold encodeComponent
  simp only [List.append_assoc]
  refine Reads.bind (readUleb_reads _) (Reads.bind (readString_reads _) (Reads.bind (readList_reads _ fun f _ => ?_)
    (Reads.bind_last (readFlag_reads _) (Reads.pure _))))
  exact Reads.bind (readString_reads _) (Reads.bind_last (readKind_reads _) (Reads.pure _))

theorem readField_reads {strings : List (List UInt8)} {kind : FieldKind} {value : Field} (hfits : value.fits kind = true)
    (hstrings : ∀ bs, value = .bytes bs → bs ∈ strings) :
    Reads (readField strings kind) (encodeField strings kind value) value := by
  have natural (i : Int) (hi : 0 ≤ i) :
      Reads (do pure (Field.integer (← readUleb))) (uleb i.toNat) (.integer i) :=
    Reads.bind_last (readUleb_reads _) (Reads.pure_of_eq (congrArg _ (Int.toNat_of_nonneg hi)))
  cases kind <;> cases value <;> simp only [Field.fits, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hfits
  case entity.entity => exact Reads.bind_last (readUleb_reads _) (Reads.pure _)
  case entities.entities => exact Reads.bind_last (readList_reads _ fun e _ => readUleb_reads e) (Reads.pure _)
  case i32.integer => exact Reads.bind_last (readSleb_reads _) (Reads.pure _)
  case bytes.bytes bs =>
    refine Reads.bind_last (readUleb_reads _) ?_
    have hmem := List.idxOf_lt_length_of_mem (hstrings bs rfl)
    simp only [List.getElem?_eq_getElem hmem, List.getElem_idxOf hmem]
    exact Reads.pure _
  all_goals exact natural _ hfits.1

theorem readPayload_reads {strings : List (List UInt8)} : ∀ {fields : List (String × FieldKind)} {payload : List Field},
    fields.length = payload.length → (∀ pair ∈ fields.zip payload, pair.2.fits pair.1.2 = true) →
    (∀ bs, .bytes bs ∈ payload → bs ∈ strings) →
    Reads (readPayload strings fields) (encodePayload strings fields payload) payload
  | [], [], _, _, _ => Reads.pure _
  | (_, _) :: _, value :: _, hlength, hfits, hstrings => by
    simp only [List.zip_cons_cons, List.forall_mem_cons] at hfits
    unfold encodePayload
    rw [List.zip_cons_cons, List.flatMap_cons]
    exact Reads.bind (readField_reads hfits.1 fun bs h => hstrings bs (h ▸ List.mem_cons_self))
      (Reads.bind_last (readPayload_reads (Nat.succ.inj hlength) hfits.2 fun bs h => hstrings bs (List.mem_cons_of_mem _ h))
        (Reads.pure _))

theorem readKey_reads (previous key : Key) : Reads (readKey previous) (encodeKey previous key) key := by
  unfold encodeKey readKey
  split
  · rename_i h
    refine Reads.bind_last (readUleb_reads _) ?_
    rw [ite_eq_right (by simp only [beq_iff_eq]; exact Nat.sub_ne_zero_of_lt h.2.2)]
    refine Reads.pure_of_eq ?_
    rw [h.1, h.2.1, Nat.add_sub_cancel' (Nat.le_of_lt h.2.2)]
  · simp only [List.append_assoc]
    exact Reads.bind (readUleb_reads 0) (Reads.bind (readUleb_reads _) (Reads.bind (readUleb_reads _)
      (Reads.bind_last (readUleb_reads _) (Reads.pure _))))

theorem readRows_reads {schema : Schema} {strings : List (List UInt8)} : ∀ (rows : List (Key × List Field)) (previous : Key),
    ((previous :: rows.map Prod.fst).Pairwise fun a b => compare a b = .lt) →
    (∀ row ∈ rows, ∃ c, schema.component? row.1.component = some c ∧ c.fields.length = row.2.length ∧
      (∀ pair ∈ c.fields.zip row.2, pair.2.fits pair.1.2 = true) ∧ ∀ bs, .bytes bs ∈ row.2 → bs ∈ strings) →
    Reads (readRows schema strings rows.length previous) (encodeRows schema strings previous rows) rows
  | [], _, _, _ => Reads.pure _
  | (key, payload) :: rest, previous, horder, hrows => by
    obtain ⟨c, hc, hlength, hfits, hstrings⟩ := hrows _ List.mem_cons_self
    rw [List.map_cons, List.pairwise_cons] at horder
    simp only [encodeRows, List.length_cons, readRows, List.append_assoc, hc, Option.map_some, Option.getD_some]
    refine Reads.bind (readKey_reads previous key) ?_
    simp only [horder.1 key List.mem_cons_self, beq_self_eq_true, ite_true, hc]
    exact Reads.bind (readPayload_reads hlength hfits hstrings) (Reads.bind_last
      (readRows_reads rest key horder.2 fun row h => hrows row (List.mem_cons_of_mem _ h)) (Reads.pure _))

theorem Key.first_lt {key : Key} (h : key.entity ≠ 0) : compare Key.first key = .lt := by
  obtain ⟨c, p, e⟩ := key
  simp only [compare, compareLex, compareOn, Key.first, compareOfLessAndEq]
  rcases c with _ | c <;> rcases p with _ | p <;> simp_all [Nat.pos_iff_ne_zero, Ordering.then]

theorem table_ofList_toList (table : ExtTreeMap Key (List Field)) : ExtTreeMap.ofList table.toList = table := by
  refine ExtTreeMap.ext_getElem? fun key => ?_
  cases h : table[key]? with
  | some payload =>
    exact ExtTreeMap.getElem?_ofList_of_mem (compare_self) (ExtTreeMap.distinct_keys_toList)
      (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr h)
  | none =>
    refine ExtTreeMap.getElem?_ofList_of_contains_eq_false ?_
    simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map, Prod.exists, not_exists, not_and]
    rintro k payload hk rfl
    rw [ExtTreeMap.mem_toList_iff_getElem?_eq_some, h] at hk
    cases hk

/-- **[EC-RoundTrip] A well-formed store that is written reads back equal.** -/
theorem readStore_reads {s : Store} (h : s.wellFormed = true) : Reads readStore (encodeStore s) s := by
  have hs := (Store.wellFormed_iff s).mp h
  unfold encodeStore
  simp only [List.append_assoc]
  refine Reads.bind (readList_reads _ fun c _ => readComponent_reads c) (Reads.bind (readUleb_reads _)
    (Reads.bind (readList_reads _ fun bs _ => ?_) (Reads.bind (readUleb_reads _) (Reads.bind_last
      (readRows_reads s.table.toList Key.first ?_ ?_) ?_))))
  · have := readList_reads (d := readByte) (encode := fun b => [b]) bs fun b _ => readByte_reads b
    exact this
  · rw [List.pairwise_cons]
    refine ⟨fun key hkey => ?_, ?_⟩
    · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hkey
      have := hs.2.2 row.1 row.2 (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hrow)
      simp only [Store.accepts, Bool.and_eq_true, bne_iff_ne] at this
      exact Key.first_lt this.1.1.1
    · rw [ExtTreeMap.map_fst_toList_eq_keys]
      exact ExtTreeMap.ordered_keys
  · intro row hrow
    have := hs.2.2 row.1 row.2 (ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hrow)
    simp only [Store.accepts, Bool.and_eq_true] at this
    split at this
    · rename_i c hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at this
      refine ⟨c, hc, this.2.1.2, this.2.2, fun bs hbs => ?_⟩
      simp only [Store.strings, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap]
      exact ⟨row, hrow, _, hbs, rfl⟩
    · simp at this
  · have : (ExtTreeMap.ofList s.table.toList : ExtTreeMap Key (List Field)) = s.table := table_ofList_toList _
    simp only [this]
    rw [ite_eq_left h]
    exact Reads.pure _

/-- So a file with nothing else in it gives the store back. -/
theorem exec_encodeStore {s : Store} (h : s.wellFormed = true) :
    readStore.exec ⟨(encodeStore s).toArray⟩ = .ok s := by
  have := readStore_reads h [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] at this
  simp [Decoder.exec, this, ByteArray.size, bind, Except.bind, pure, Except.pure]

end Ecrs
