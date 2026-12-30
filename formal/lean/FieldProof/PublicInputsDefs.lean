import FieldProof.SumcheckDefs
/-! A field model of the public-input delta, which both the core and develop's reference
follow: two running products and the offsets of their next factors. -/

namespace PublicInputs

open Sumcheck (F)

/-- The big-endian number of the bytes `b 0, ..., b (n - 1)`. -/
def beAcc (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => beAcc b n * 256 + b n

/-- Bytes below `256` give a number below `256^n`. -/
theorem beAcc_lt (b : ℕ → ℕ) (hb : ∀ k, b k < 256) (n : ℕ) : beAcc b n < 256 ^ n := by
  induction n with
  | zero => simp [beAcc]
  | succ n ih =>
    simp only [beAcc, pow_succ]
    have := hb n
    nlinarith

end PublicInputs
