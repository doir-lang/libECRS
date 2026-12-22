/-!
# Reading and Writing Bytes

The pieces every binary format here is made of: numbers, flags, text and lists, each written to bytes and read back.
A format built from them reads back what it wrote, and that is proved piece by piece (`Proofs/Bytes`).
-/

namespace Ecrs

/-! ## Encoding -/

/-- **[EC-Bytes] Numbers take only the bytes they need.**

Integers are LEB128: seven bits to a byte, lowest first, with the high bit set on every byte but the last; `uleb` is for naturals and `sleb` for signed integers.
Text is its byte length followed by its UTF-8 bytes, a list is its length followed by its elements, and a flag is one byte, 0 or 1. -/
def uleb (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: uleb (n / 128)
termination_by n
decreasing_by omega

def sleb (i : Int) : List UInt8 :=
  let byte := i % 128          -- in 0..127 (Int.emod is non-negative)
  let rest := (i - byte) / 128
  let done := (rest == 0 && byte < 64) || (rest == -1 && byte ≥ 64)
  if h : done then [UInt8.ofNat byte.toNat] else UInt8.ofNat (byte.toNat + 128) :: sleb rest
termination_by i.natAbs
decreasing_by
  simp only [done, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  omega

def encodeString (s : String) : List UInt8 := let bs := s.toUTF8.data.toList; uleb bs.length ++ bs
def encodeList {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  uleb xs.length ++ xs.flatMap f
def encodeFlag (b : Bool) : List UInt8 := [if b then 1 else 0]

/-! ## Decoding -/

/-- A decoder reads from a byte array at a position, failing with a message. -/
abbrev Decoder := StateT Nat (ReaderT ByteArray (Except String))

def Decoder.exec {α : Type} (d : Decoder α) (bytes : ByteArray) : Except String α := do
  let (a, pos) ← (StateT.run d 0).run bytes
  if pos == bytes.size then pure a
  else throw s!"{bytes.size - pos} unexpected bytes at offset {pos}"

def readByte : Decoder UInt8 := do
  let bytes ← read
  let pos ← get
  if h : pos < bytes.size then
    set (pos + 1); pure bytes[pos]
  else throw s!"the file ends at offset {pos} in the middle of a value"

/-- The error of a value cut off by the end of the file. -/
def endOfFile {α : Type} : Decoder α := do
  throw s!"the file ends at offset {← get} in the middle of a value"

/-- Readers of values of unbounded length (LEB128 numbers, nested data) take fuel to be total.
Every step consumes at least one byte, so the byte count of the file is always enough: running out of fuel means the file ended. -/
def fileFuel : Decoder Nat := do pure (← read).size

def readUleb : Decoder Nat := do go (← fileFuel) 0 1
where
  go : Nat → Nat → Nat → Decoder Nat
    | 0, _, _ => endOfFile
    | fuel + 1, acc, scale => do
      let b ← readByte
      let acc := acc + (b.toNat % 128) * scale
      if b.toNat < 128 then pure acc else go fuel acc (scale * 128)

def readSleb : Decoder Int := do go (← fileFuel) 0 1
where
  go : Nat → Int → Nat → Decoder Int
    | 0, _, _ => endOfFile
    | fuel + 1, acc, scale => do
      let b ← readByte
      let acc := acc + ((b.toNat % 128 : Nat) : Int) * scale
      if b.toNat < 128 then
        pure (if b.toNat % 128 ≥ 64 then acc - (scale * 128 : Nat) else acc)
      else go fuel acc (scale * 128)

def readFlag : Decoder Bool := do
  match (← readByte) with
  | 0 => pure false
  | 1 => pure true
  | b => throw s!"expected a flag byte 0 or 1, found {b}"

/-- Read `count` values. -/
def readCount {α : Type} (d : Decoder α) : Nat → Decoder (List α)
  | 0 => pure []
  | count + 1 => do let x ← d; let xs ← readCount d count; pure (x :: xs)

def readList {α : Type} (d : Decoder α) : Decoder (List α) := do
  readCount d (← readUleb)

def readString : Decoder String := do
  let bytes ← readList readByte
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some s => pure s
  | none => throw "a string is not valid UTF-8"

/-- Read exactly the bytes `expected`. -/
def readMagic : List UInt8 → Decoder Unit
  | [] => pure ()
  | expected :: rest => do
    if (← readByte) != expected then throw "the file does not start with its magic"
    readMagic rest

#guard (Decoder.exec readUleb ⟨(uleb 624485).toArray⟩).toOption == some 624485
#guard [0, 1, 63, 64, -1, -64, -65, 127, -128, 1000000, -1000000, 2^63, -(2^63)].all
  fun (i : Int) => (Decoder.exec readSleb ⟨(sleb i).toArray⟩).toOption == some i

end Ecrs
