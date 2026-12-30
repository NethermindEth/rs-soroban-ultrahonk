import FieldProof.SumcheckDefs
/-! A field model of the public-input delta, which both the core and develop's reference
follow: two running products and the offsets of their next factors. -/

namespace PublicInputs

open Sumcheck (F)

/-- The running values: numerator, denominator and the offsets of their next factors. -/
structure St where
  num : F
  den : F
  nacc : F
  dacc : F

/-- One public input `x`: one factor per product, then both offsets move by `beta`. -/
def St.step (s : St) (beta x : F) : St :=
  ⟨s.num * (s.nacc + x), s.den * (s.dacc + x), s.nacc + beta, s.dacc - beta⟩

/-- The empty products for `beta`, `gamma` and the row `offset` of the first input. -/
def init (beta gamma : F) (offset : ℕ) : St :=
  ⟨1, 1, gamma + beta * (((2^28 : ℕ) : F) + (offset : F)), gamma - beta * ((offset : F) + 1)⟩

/-- `s` after the inputs `xs 0, ..., xs (n - 1)`. -/
def run (beta : F) (xs : ℕ → F) : ℕ → St → St
  | 0, s => s
  | n + 1, s => (run beta xs n s).step beta (xs n)

/-- The products after `n` inputs `xs`, then the eight limbs `ls`. -/
def model (beta gamma : F) (offset : ℕ) (xs : ℕ → F) (n : ℕ) (ls : ℕ → F) : St :=
  run beta ls 8 (run beta xs n (init beta gamma offset))

/-- `run` reads `xs` only below `n`. -/
theorem run_congr (beta : F) (xs ys : ℕ → F) (n : ℕ) (s : St) (h : ∀ k < n, xs k = ys k) :
    run beta xs n s = run beta ys n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih fun k hk => h k (by omega), h n (by omega)]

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
