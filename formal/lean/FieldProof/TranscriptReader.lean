import FieldProof.TranscriptRefDefs
import FieldProof.TranscriptBytes
/-! Specs of develop's `Reader` in `src/reference_transcript.rs`: each read takes the next
words of the proof, and an accepted scalar or limb encodes back to its word. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Claims (U4)
open PublicInputs (bytes beAcc beAcc_32)

/-- Byte `i` of a big-endian number of `n` bytes. -/
theorem beAcc_byte (b : ℕ → ℕ) (hb : ∀ k, b k < 256) (n i : ℕ) (hi : i < n) :
    beAcc b n / 256 ^ (n - 1 - i) % 256 = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [beAcc]
    have := hb n
    by_cases h : i = n
    · subst h; simp; omega
    · rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ', ← Nat.div_div_eq_div_mul,
        show (beAcc b n * 256 + b n) / 256 = beAcc b n by omega]
      exact ih (by omega)

/-- A number whose first `m` bytes are zero is below `256 ^ (n - m)`. -/
theorem beAcc_lt_zero (b : ℕ → ℕ) (hb : ∀ k, b k < 256) (m : ℕ) (hz : ∀ k < m, b k = 0)
    (n : ℕ) (hn : m ≤ n) : beAcc b n < 256 ^ (n - m) := by
  induction n with
  | zero => simp [beAcc]
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h
      have : ∀ j ≤ n + 1, beAcc b j = 0 := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj => simp only [beAcc]; rw [ihj (by omega), hz j (by omega)]
      rw [this _ le_rfl]; simp
    · have := ih (by omega)
      have := hb n
      simp only [beAcc]
      rw [show n + 1 - m = (n - m) + 1 by omega, pow_succ]
      nlinarith

/-- The 32 big-endian bytes of the number of `w` are `w`. -/
theorem be32_beNum (w : Array U8 32#usize) : be32 (Consistency.Core.beNum w) = w.val := by
  symm
  apply eq_be32 _ _ (by simp)
  intro i hi
  rw [← beAcc_32]
  have hb : ∀ k, bytes w k < 256 := fun k => by unfold bytes; scalar_tac
  rw [show 31 - i = 32 - 1 - i by omega, beAcc_byte _ hb 32 i hi]
  rfl

/-- Words `o` and `o + 1`, entry by entry. -/
theorem seg_get (pf : List U8) (o c k : ℕ) (hk : k < 32 * c) (hl : 32 * (o + c) ≤ pf.length) :
    (seg pf o c)[k]! = pf[32 * o + k]! := by
  unfold seg
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]
  simp

end Tx
