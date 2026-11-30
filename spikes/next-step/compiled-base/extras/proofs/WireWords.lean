module
public import LeanUI.Testing.Wire
import all LeanUI.Testing.Wire
import all LeanUI.Patch
import Init.Internal.Order.While
/-!
# Spike: the word layer of the wire protocol, writer against reader

`LeanUI.pushU32` (the Lean body the inline C stands for) against `LeanUI.Testing.Wire.words`
(the `while` loop the strict decoder reads a buffer with). Both are the repo's definitions.
-/
public section
namespace LeanUI.Testing.Wire
open LeanUI

/-- The little-endian word at byte `i` (the expression in `words`). -/
def wordAt (ops : ByteArray) (i : Nat) : UInt32 :=
  ops[i]!.toUInt32 ||| ops[i+1]!.toUInt32 <<< 8 ||| ops[i+2]!.toUInt32 <<< 16 ||| ops[i+3]!.toUInt32 <<< 24

/-- The loop of `words`, by recursion. -/
def wordsFrom (ops : ByteArray) (out : Array UInt32) (i : Nat) : Array UInt32 × Nat :=
  if i + 3 < ops.size then wordsFrom ops (out.push (wordAt ops i)) (i + 4) else (out, i)
termination_by ops.size - i

/-- The `while` loop of `words` (as the `do` elaborator wrote it) is `wordsFrom`. -/
theorem words_loop (ops : ByteArray) (out : Array UInt32) (i : Nat) :
    (Lean.Loop.forIn (m := Id) Lean.Loop.mk (out, i) fun (_ : Unit) (s : Array UInt32 × Nat) =>
        if s.2 + 3 < ops.size then
          pure (ForInStep.yield (s.1.push (ops[s.2]!.toUInt32 ||| ops[s.2 + 1]!.toUInt32 <<< 8 |||
            ops[s.2 + 2]!.toUInt32 <<< 16 ||| ops[s.2 + 3]!.toUInt32 <<< 24), s.2 + 4))
        else pure (ForInStep.done (s.1, s.2)))
      = pure (wordsFrom ops out i) := by
  induction out, i using wordsFrom.induct ops with
  | case1 out i h ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [h, ite_true, pure_bind]
    rw [wordsFrom, ite_eq_left h]
    exact ih
  | case2 out i h =>
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp only [h, ite_false, pure_bind]
    rw [wordsFrom, ite_eq_right h]

theorem words_eq_wordsFrom (ops : ByteArray) :
    words ops = (wordsFrom ops (Array.mkEmpty (ops.size / 4)) 0).1 := by
  have h := words_loop ops (Array.mkEmpty (ops.size / 4)) 0
  unfold words
  exact congrArg (fun (x : Id (Array UInt32 × Nat)) => x.run.1) h

/-! ## `pushU32` seen by the reader -/

theorem size_pushU32 (b : ByteArray) (x : UInt32) : (pushU32 b x).size = b.size + 4 := by
  simp [pushU32, ByteArray.size_push]

/-- Bytes below the old size are untouched. -/
theorem getElem!_pushU32_lt (b : ByteArray) (x : UInt32) (j : Nat) (h : j < b.size) :
    (pushU32 b x)[j]! = b[j]! := by
  simp only [pushU32, ByteArray.getElem!_push, ByteArray.size_push]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Four bytes, least significant first, read back as the word. -/
theorem le_roundtrip (x : UInt32) :
    x.toUInt8.toUInt32 ||| (x >>> 8).toUInt8.toUInt32 <<< 8 ||| (x >>> 16).toUInt8.toUInt32 <<< 16 |||
      (x >>> 24).toUInt8.toUInt32 <<< 24 = x := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_ofNat]
  apply Nat.eq_of_testBit_eq
  intro i
  have hx : x.toNat < 2 ^ 32 := x.toNat_lt
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
  have e8 : 8 % 2 ^ 32 % 32 = 8 := by decide
  have e16 : 16 % 2 ^ 32 % 32 = 16 := by decide
  have e24 : 24 % 2 ^ 32 % 32 = 24 := by decide
  rw [e8, e16, e24]
  rcases Nat.lt_or_ge i 8 with h | h
  · have h1 : ¬ i ≥ 8 := by omega
    have h2 : ¬ i ≥ 16 := by omega
    have h3 : ¬ i ≥ 24 := by omega
    simp [h, h1, h2, h3]
  · rcases Nat.lt_or_ge i 16 with h' | h'
    · have a : 8 + (i - 8) = i := by omega
      have h0 : ¬ i < 8 := by omega
      have h2 : ¬ i ≥ 16 := by omega
      have h3 : ¬ i ≥ 24 := by omega
      have h4 : i - 8 < 8 := by omega
      have h5 : i < 32 := by omega
      simp [h, h0, h2, h3, h4, h5, a]
    · rcases Nat.lt_or_ge i 24 with h'' | h''
      · have a : 16 + (i - 16) = i := by omega
        have h0 : ¬ i < 8 := by omega
        have h1 : ¬ i - 8 < 8 := by omega
        have h3 : ¬ i ≥ 24 := by omega
        have h4 : i - 16 < 8 := by omega
        have h5 : i < 32 := by omega
        simp [h', h0, h1, h3, h4, h5, a]
      · rcases Nat.lt_or_ge i 32 with h3 | h3
        · have a : 24 + (i - 24) = i := by omega
          have h0 : ¬ i < 8 := by omega
          have h1 : ¬ i - 8 < 8 := by omega
          have h2 : ¬ i - 16 < 8 := by omega
          have h4 : i - 24 < 8 := by omega
          simp [h'', h0, h1, h2, h3, h4, a]
        · have h0 : ¬ i < 8 := by omega
          have h5 : ¬ i < 32 := by omega
          have hb : x.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h3))
          simp [h0, h5, hb]

theorem wordAt_pushU32_lt (b : ByteArray) (x : UInt32) (i : Nat) (h : i + 3 < b.size) :
    wordAt (pushU32 b x) i = wordAt b i := by
  simp only [wordAt]
  rw [getElem!_pushU32_lt b x i (by omega), getElem!_pushU32_lt b x (i + 1) (by omega),
    getElem!_pushU32_lt b x (i + 2) (by omega), getElem!_pushU32_lt b x (i + 3) (by omega)]

theorem wordAt_pushU32_size (b : ByteArray) (x : UInt32) : wordAt (pushU32 b x) b.size = x := by
  have h0 : (pushU32 b x)[b.size]! = x.toUInt8 := by
    simp only [pushU32, ByteArray.getElem!_push, ByteArray.size_push]
    repeat' (first | rfl | omega | split)
  have h1 : (pushU32 b x)[b.size + 1]! = (x >>> 8).toUInt8 := by
    simp only [pushU32, ByteArray.getElem!_push, ByteArray.size_push]
    repeat' (first | rfl | omega | split)
  have h2 : (pushU32 b x)[b.size + 2]! = (x >>> 16).toUInt8 := by
    simp only [pushU32, ByteArray.getElem!_push, ByteArray.size_push]
    repeat' (first | rfl | omega | split)
  have h3 : (pushU32 b x)[b.size + 3]! = (x >>> 24).toUInt8 := by
    simp only [pushU32, ByteArray.getElem!_push, ByteArray.size_push]
    repeat' (first | rfl | omega | split)
  rw [wordAt, h0, h1, h2, h3]
  exact le_roundtrip x

theorem wordsFrom_pushU32 (b : ByteArray) (x : UInt32) (hb : b.size % 4 = 0) (out : Array UInt32) (i : Nat)
    (hi : i % 4 = 0) (hle : i ≤ b.size) :
    (wordsFrom (pushU32 b x) out i).1 = (wordsFrom b out i).1.push x := by
  induction out, i using wordsFrom.induct b with
  | case1 out i h ih =>
    rw [wordsFrom.eq_1 (pushU32 b x), ite_eq_left (by rw [size_pushU32]; omega), wordsFrom.eq_1 b, ite_eq_left h,
      wordAt_pushU32_lt b x i h]
    exact ih (by omega) (by omega)
  | case2 out i h =>
    have hib : i = b.size := by omega
    subst hib
    rw [wordsFrom.eq_1 (pushU32 b x), ite_eq_left (by rw [size_pushU32]; omega), wordsFrom.eq_1 (pushU32 b x),
      ite_eq_right (by rw [size_pushU32]; omega), wordsFrom.eq_1 b, ite_eq_right h, wordAt_pushU32_size]

/-- **The word layer round trip.** On a buffer of whole words, the reader sees what `pushU32`
wrote: the words before, then the new one. -/
theorem words_pushU32 (b : ByteArray) (x : UInt32) (hb : b.size % 4 = 0) :
    words (pushU32 b x) = (words b).push x := by
  rw [words_eq_wordsFrom, words_eq_wordsFrom]
  exact wordsFrom_pushU32 b x hb _ 0 rfl (Nat.zero_le _)

theorem size_pushU32_mod (b : ByteArray) (x : UInt32) (hb : b.size % 4 = 0) : (pushU32 b x).size % 4 = 0 := by
  rw [size_pushU32]; omega

/-! ## The engine's writers (`LeanUI.Buf`), seen by the reader -/

theorem words_w (b : Buf) (x : UInt32) (hb : b.ops.size % 4 = 0) :
    words (b.w x).ops = (words b.ops).push x :=
  words_pushU32 b.ops x hb

theorem size_w_mod (b : Buf) (x : UInt32) (hb : b.ops.size % 4 = 0) : (b.w x).ops.size % 4 = 0 :=
  size_pushU32_mod b.ops x hb

/-- `APPEND_CHILD parent child` as the reader's words: the opcode, then the two handles. -/
theorem words_appendChild (b : Buf) (p c : UInt32) (hb : b.ops.size % 4 = 0) :
    words (b.appendChild p c).ops = words b.ops ++ #[Op.appendChild, p, c] := by
  have h1 := size_w_mod b Op.appendChild hb
  have h2 := size_w_mod (b.w Op.appendChild) p h1
  rw [Buf.appendChild, words_w _ c h2, words_w _ p h1, words_w _ Op.appendChild hb]
  apply Array.ext'
  simp

/-- `INSERT_BEFORE parent child ref`. -/
theorem words_insertBefore (b : Buf) (p c r : UInt32) (hb : b.ops.size % 4 = 0) :
    words (b.insertBefore p c r).ops = words b.ops ++ #[Op.insertBefore, p, c, r] := by
  have h1 := size_w_mod b Op.insertBefore hb
  have h2 := size_w_mod (b.w Op.insertBefore) p h1
  have h3 := size_w_mod ((b.w Op.insertBefore).w p) c h2
  rw [Buf.insertBefore, words_w _ r h3, words_w _ c h2, words_w _ p h1, words_w _ Op.insertBefore hb]
  apply Array.ext'
  simp

/-- The operand count the reader's table gives `INSERT_BEFORE` is the number of words its writer
emits (one row of the table that today is kept by hand in four places). -/
theorem width_insertBefore_matches (b : Buf) (p c r : UInt32) (hb : b.ops.size % 4 = 0) :
    width Op.insertBefore = some ((words (b.insertBefore p c r).ops).size - (words b.ops).size) := by
  rw [words_insertBefore b p c r hb]
  simp [width, Op.insertBefore, Op.createElement, Op.createText, Op.setAttr, Op.removeAttr, Op.setPropStr,
    Op.setPropBool, Op.setPropNum, Op.removeProp, Op.setText, Op.appendChild]

end LeanUI.Testing.Wire

open LeanUI.Testing.Wire in
#print axioms words_eq_wordsFrom
open LeanUI.Testing.Wire in
#print axioms words_pushU32
open LeanUI.Testing.Wire in
#print axioms words_insertBefore
open LeanUI.Testing.Wire in
#print axioms width_insertBefore_matches
