import FieldProof.PublicInputsCore
/-! The model of the transcript stage: the bytes each hash call
takes and the challenge each call gives. Hash `k` since the start log `L0` returns digest `k`
of `D`, whatever it hashes, so challenge `k` is digest `k` modulo `r`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv)

/-- The byte `n mod 256`. -/
def byte (n : ℕ) : U8 := ⟨BitVec.ofNat _ n⟩

theorem byte_val (n : ℕ) : (byte n).val = n % 256 := by
  simp [byte, UScalar.val]

/-- The 32 big-endian bytes of `x mod 2^256`. -/
def be32 (x : ℕ) : List U8 := (List.range 32).map fun i => byte (x / 256 ^ (31 - i))

@[simp] theorem be32_length (x : ℕ) : (be32 x).length = 32 := by simp [be32]

/-- A list of 32 bytes whose byte `i` is byte `31 - i` of `x` is `be32 x`. -/
theorem eq_be32 (l : List U8) (x : ℕ) (hl : l.length = 32)
    (h : ∀ i < 32, (l[i]!).val = x / 256 ^ (31 - i) % 256) : l = be32 x := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < 32 := by omega
  have := h i hi
  rw [getElem!_pos l i h1] at this
  simp only [be32, List.getElem_map, List.getElem_range]
  apply UScalar.eq_of_val_eq
  rw [this, byte_val]

/-- Digest `k` of `D`: entry `k` of `D`, or zeros past its end. -/
def dig (D : Slice (Array U8 32#usize)) (k : ℕ) : Array U8 32#usize :=
  if k < D.length then D.val[k]! else Array.repeat 32#usize 0#u8

/-- Words `o .. o + c` of the proof bytes `pf`. -/
def seg (pf : List U8) (o c : ℕ) : List U8 := (pf.drop (32 * o)).take (32 * c)

theorem seg_append (pf : List U8) (o a b : ℕ) :
    seg pf o a ++ seg pf (o + a) b = seg pf o (a + b) := by
  unfold seg
  rw [Nat.mul_add 32 a b, List.take_add, List.drop_drop, Nat.mul_add]

theorem seg_length (pf : List U8) (o c : ℕ) (h : 32 * (o + c) ≤ pf.length) :
    (seg pf o c).length = 32 * c := by
  simp only [seg, List.length_take, List.length_drop]; omega

/-- Setting entry `i` leaves entry `k ≠ i`. -/
theorem get_set_ne {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (k : ℕ)
    (h : k ≠ i.val) : (a.set i x).val[k]! = a.val[k]! := by
  have := Array.getElem!_Nat_set_ne a i k x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  exact this

/-- Setting entry `i` puts `x` there. -/
theorem get_set_eq {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : (a.set i x).val[i.val]! = x := by
  simp [h]

end Tx
