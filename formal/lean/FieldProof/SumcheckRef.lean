import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
/-! Specs of the reference sumcheck arithmetic in `src/reference_sumcheck.rs`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck

open Claims (U4)

/-- Reduction modulo `r` keeps the cast to `F`. -/
theorem cast_mod (n : ℕ) : ((n % r : ℕ) : F) = n := ZMod.natCast_mod n r

-- The input bounds stay in the statement for callers; `mul_mod` does not need `hp` or `hu`.
/-- `2^261` is not zero in `F`. -/
theorem Rm_ne : Rm ≠ 0 := by
  unfold Rm
  refine pow_ne_zero _ ?_
  have : ((2 : ℕ) : F) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; unfold r; norm_num
  simpa using this

end Sumcheck
