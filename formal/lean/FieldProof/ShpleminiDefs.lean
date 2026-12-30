import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.SumcheckRef
/-! Field model of develop's Shplemini batch opening (`batch_opening_claim` and `g1_msm` in
develop's `shplemini.rs`): the MSM terms or the error, as a function of the stage inputs.
Each value follows develop's order of operations; slot `i` of the MSM has the closed forms
`point i` and `scalar i`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Shplemini

open Sumcheck (F)

variable (s : Scalars)

/-- Word `k` of a number below `2^256`, least significant first. -/
def w64 (x : ℕ) (k : ℕ) : U64 :=
  U64.ofNatCore (x / 2 ^ (64 * k) % 2 ^ 64) (by
    have := Nat.mod_lt (x / 2 ^ (64 * k)) (show 0 < 2 ^ 64 by norm_num)
    simpa [UScalarTy.numBits] using this)

/-- The words that the host takes for a scalar: its canonical value, least significant first. -/
def wordsOf (x : F) : Array U64 4#usize :=
  Array.make 4#usize [w64 x.val 0, w64 x.val 1, w64 x.val 2, w64 x.val 3]

/-! ### Facts for the algebra -/

/-! ### The slots of the MSM -/

end Shplemini
