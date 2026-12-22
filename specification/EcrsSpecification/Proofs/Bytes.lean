import EcrsSpecification.«02_Bytes»

/-!
# Bytes Read Back

`Reads d encoding value` says that the decoder `d`, started at `encoding` anywhere in a file, returns `value` and stops right after it.
It holds for one byte and is closed under sequencing (`Reads.bind`), so it builds up from the primitives to whole formats.
-/

namespace Ecrs

/-- The decoder `d` reads `encoding` as `value`, wherever `encoding` sits in a file and whatever follows it, and stops right after it. -/
def Reads {α : Type} (d : Decoder α) (encoding : List UInt8) (value : α) : Prop :=
  ∀ before after : List UInt8,
    (d.run before.length).run ⟨(before ++ encoding ++ after).toArray⟩ = .ok (value, before.length + encoding.length)

theorem Reads.pure {α : Type} (value : α) : Reads (Pure.pure value) [] value := by
  intro before after
  rfl

theorem Decoder.bind_apply {α β : Type} (d : Decoder α) (f : α → Decoder β) (position : Nat) (bytes : ByteArray) :
    (d >>= f) position bytes = (d position bytes).bind (fun result => f result.1 result.2 bytes) := rfl

@[simp] theorem Decoder.read_apply (position : Nat) (bytes : ByteArray) :
    (read : Decoder ByteArray) position bytes = .ok (bytes, position) := rfl

@[simp] theorem Decoder.get_apply (position : Nat) (bytes : ByteArray) :
    (get : Decoder Nat) position bytes = .ok (position, position) := rfl

@[simp] theorem Decoder.set_apply (next position : Nat) (bytes : ByteArray) :
    (set next : Decoder PUnit) position bytes = .ok (⟨⟩, next) := rfl

@[simp] theorem Decoder.pure_apply {α : Type} (value : α) (position : Nat) (bytes : ByteArray) :
    (Pure.pure value : Decoder α) position bytes = .ok (value, position) := rfl

@[simp] theorem Decoder.throw_apply {α : Type} (message : String) (position : Nat) (bytes : ByteArray) :
    (throw message : Decoder α) position bytes = .error message := rfl

theorem Reads.bind {α β : Type} {d : Decoder α} {f : α → Decoder β} {first second : List UInt8} {x : α} {y : β}
    (hd : Reads d first x) (hf : Reads (f x) second y) : Reads (d >>= f) (first ++ second) y := by
  intro before after
  have h1 := hd before (second ++ after)
  have h2 := hf (before ++ first) after
  simp only [List.append_assoc, List.length_append, StateT.run, ReaderT.run] at h1 h2 ⊢
  rw [Decoder.bind_apply, h1]
  simp only [Except.bind]
  rw [h2, Nat.add_assoc]

theorem readByte_apply (position : Nat) (bytes : ByteArray) :
    readByte position bytes =
      if h : position < bytes.size then Except.ok (bytes[position], position + 1)
      else Except.error s!"the file ends at offset {position} in the middle of a value" := by
  unfold readByte
  simp only [Decoder.bind_apply, Decoder.read_apply, Decoder.get_apply, Except.bind]
  split <;> simp [Decoder.bind_apply, Except.bind]

theorem readByte_reads (b : UInt8) : Reads readByte [b] b := by
  intro before after
  have hsize : before.length < (ByteArray.mk (before ++ [b] ++ after).toArray).size := by simp [ByteArray.size]
  simp only [StateT.run, ReaderT.run]
  rw [readByte_apply, dite_eq_left hsize]
  simp only [List.length_singleton, Except.ok.injEq, Prod.mk.injEq, and_true]
  show (before ++ [b] ++ after).toArray[before.length] = b
  simp

theorem Reads.pure_of_eq {α : Type} {value result : α} (h : value = result) : Reads (Pure.pure value) [] result := by
  subst h; exact Reads.pure value

theorem Reads.bind_last {α β : Type} {d : Decoder α} {f : α → Decoder β} {encoding : List UInt8} {x : α} {y : β}
    (hd : Reads d encoding x) (hf : Reads (f x) [] y) : Reads (d >>= f) encoding y := by
  have h := Reads.bind hd hf
  rwa [List.append_nil] at h

theorem fileFuel_apply (position : Nat) (bytes : ByteArray) : fileFuel position bytes = .ok (bytes.size, position) := rfl

/-- A reader that takes the file's byte count as fuel reads whatever it reads with any fuel at least as long as the encoding. -/
theorem Reads.withFuel {α : Type} {d : Nat → Decoder α} {encoding : List UInt8} {value : α}
    (h : ∀ fuel, encoding.length ≤ fuel → Reads (d fuel) encoding value) : Reads (fileFuel >>= d) encoding value := by
  intro before after
  simp only [StateT.run, ReaderT.run]
  rw [Decoder.bind_apply, fileFuel_apply]
  simp only [Except.bind]
  exact h _ (by simp [ByteArray.size]; omega) before after

theorem byte_toNat_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat'

theorem readUleb_go_reads (n : Nat) : ∀ fuel acc scale, (uleb n).length ≤ fuel →
    Reads (readUleb.go fuel acc scale) (uleb n) (acc + n * scale) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel acc scale hfuel
    unfold uleb at hfuel ⊢
    by_cases hsmall : n < 128
    · rw [dite_eq_left hsmall] at hfuel ⊢
      match fuel, hfuel with
      | fuel + 1, _ =>
        unfold readUleb.go
        refine Reads.bind_last (readByte_reads _) ?_
        simp only [byte_toNat_ofNat]
        rw [ite_eq_left (by omega)]
        exact Reads.pure_of_eq (by rw [Nat.mod_eq_of_lt (by omega : n < 256), Nat.mod_eq_of_lt hsmall])
    · rw [dite_eq_right hsmall] at hfuel ⊢
      simp only [List.length_cons] at hfuel
      match fuel, hfuel with
      | fuel + 1, hfuel =>
        unfold readUleb.go
        refine (List.singleton_append ▸ Reads.bind (readByte_reads _) ?_)
        simp only [byte_toNat_ofNat]
        rw [ite_eq_right (by omega)]
        have h := ih (n / 128) (by omega) fuel (acc + (n % 128 + 128) % 256 % 128 * scale) (scale * 128) (by omega)
        have hvalue : acc + (n % 128 + 128) % 256 % 128 * scale + n / 128 * (scale * 128) = acc + n * scale := by
          have hdigit : (n % 128 + 128) % 256 % 128 = n % 128 := by omega
          rw [hdigit]
          conv => rhs; rw [← Nat.mod_add_div n 128]
          simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_add]
        rwa [hvalue] at h

/-- **[EC-Uleb] ULEB128 reads back every natural number.** -/
theorem readUleb_reads (n : Nat) : Reads readUleb (uleb n) n := by
  refine Reads.withFuel fun fuel hfuel => ?_
  have h := readUleb_go_reads n fuel 0 1 hfuel
  simpa using h

theorem readSleb_go_reads (k : Nat) : ∀ (i : Int), i.natAbs = k → ∀ fuel acc scale, (sleb i).length ≤ fuel →
    Reads (readSleb.go fuel acc scale) (sleb i) (acc + i * (scale : Int)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hk fuel acc scale hfuel
    have hbyte : 0 ≤ i % 128 ∧ i % 128 < 128 := ⟨Int.emod_nonneg i (by decide), Int.emod_lt_of_pos i (by decide)⟩
    have hsplit : i = i % 128 + 128 * ((i - i % 128) / 128) := by omega
    have hnat : (UInt8.ofNat (i % 128).toNat).toNat = (i % 128).toNat := by
      rw [byte_toNat_ofNat]; omega
    have hnatHigh : (UInt8.ofNat ((i % 128).toNat + 128)).toNat = (i % 128).toNat + 128 := by
      rw [byte_toNat_ofNat]; omega
    unfold sleb at hfuel ⊢
    by_cases hdone : ((i - i % 128) / 128 == 0 && i % 128 < 64 || (i - i % 128) / 128 == -1 && i % 128 ≥ 64) = true
    · rw [dite_eq_left hdone] at hfuel ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdone
      match fuel, hfuel with
      | fuel + 1, _ =>
        unfold readSleb.go
        refine Reads.bind_last (readByte_reads _) ?_
        simp only [hnat]
        rw [ite_eq_left (by omega)]
        refine Reads.pure_of_eq ?_
        have hcast : (((i % 128).toNat % 128 : Nat) : Int) = i % 128 := by omega
        rw [hcast]
        by_cases hhigh : (i % 128).toNat % 128 ≥ 64
        · rw [ite_eq_left hhigh]
          have hi : i = i % 128 - 128 := by omega
          conv => rhs; rw [hi]
          push_cast
          rw [Int.sub_mul, Int.mul_comm (scale : Int) 128, Int.add_sub_assoc]
        · rw [ite_eq_right hhigh]
          have hi : i = i % 128 := by omega
          conv => rhs; rw [hi]
    · rw [dite_eq_right hdone] at hfuel ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hdone
      simp only [List.length_cons] at hfuel
      match fuel, hfuel with
      | fuel + 1, hfuel =>
        unfold readSleb.go
        refine (List.singleton_append ▸ Reads.bind (readByte_reads _) ?_)
        simp only [hnatHigh]
        rw [ite_eq_right (by omega)]
        have h := ih ((i - i % 128) / 128).natAbs (by omega) ((i - i % 128) / 128) rfl fuel
          (acc + (((i % 128).toNat + 128) % 128 : Nat) * (scale : Int)) (scale * 128) (by omega)
        have hvalue : acc + (((i % 128).toNat + 128) % 128 : Nat) * (scale : Int) +
            (i - i % 128) / 128 * ((scale * 128 : Nat) : Int) = acc + i * (scale : Int) := by
          have hdigit : ((((i % 128).toNat + 128) % 128 : Nat) : Int) = i % 128 := by omega
          rw [hdigit, Int.add_assoc]
          conv => rhs; rw [hsplit]
          push_cast
          simp only [Int.mul_add, Int.mul_comm, Int.mul_assoc]
        rwa [hvalue] at h

/-- **[EC-Sleb] SLEB128 reads back every integer.** -/
theorem readSleb_reads (i : Int) : Reads readSleb (sleb i) i := by
  refine Reads.withFuel fun fuel hfuel => ?_
  have h := readSleb_go_reads i.natAbs i rfl fuel 0 1 hfuel
  simpa using h

theorem readCount_reads {α : Type} {d : Decoder α} {encode : α → List UInt8} :
    ∀ (values : List α), (∀ x ∈ values, Reads d (encode x) x) →
      Reads (readCount d values.length) (values.flatMap encode) values
  | [], _ => Reads.pure []
  | x :: rest, h => by
    rw [List.flatMap_cons]
    exact Reads.bind (h x List.mem_cons_self)
      (Reads.bind_last (readCount_reads rest fun y hy => h y (List.mem_cons_of_mem x hy)) (Reads.pure _))

/-- A list reads back when each of its elements does. -/
theorem readList_reads {α : Type} {d : Decoder α} {encode : α → List UInt8} (values : List α)
    (h : ∀ x ∈ values, Reads d (encode x) x) : Reads (readList d) (encodeList encode values) values :=
  Reads.bind (readUleb_reads values.length) (readCount_reads values h)

theorem readFlag_reads (b : Bool) : Reads readFlag (encodeFlag b) b := by
  cases b
  · exact Reads.bind_last (readByte_reads 0) (Reads.pure false)
  · exact Reads.bind_last (readByte_reads 1) (Reads.pure true)

theorem flatMap_singleton_self (bytes : List UInt8) : bytes.flatMap (fun b => [b]) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih => simp [ih]

theorem fromUTF8_toUTF8 (s : String) : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
  simp only [Array.toArray_toList, String.toUTF8_eq_toByteArray]
  unfold String.fromUTF8?
  rw [dite_eq_left s.isValidUTF8]
  rfl

/-- **[EC-String] A string reads back: its UTF-8 bytes always decode.** -/
theorem readString_reads (s : String) : Reads readString (encodeString s) s := by
  have h := readList_reads (d := readByte) (encode := fun b => [b]) s.toUTF8.data.toList
    (fun b _ => readByte_reads b)
  unfold encodeList at h
  rw [flatMap_singleton_self] at h
  refine Reads.bind_last h ?_
  show Reads (match String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ with
    | some s => Pure.pure s
    | none => throw "a string is not valid UTF-8") [] s
  rw [fromUTF8_toUTF8]
  exact Reads.pure s

end Ecrs
