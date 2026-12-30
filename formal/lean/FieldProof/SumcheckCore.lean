import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
/-! What the round functions of `ultrahonk_core::sumcheck` compute, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Round

/-- An array of nine limbs. -/
abbrev A9 := Array U32 9#usize

/-- `unsigned_abs` of a literal, step by step. -/
macro "uabs" : tactic => `(tactic| ((simp [core.num.I32.unsigned_abs,
  core.num.I32.wrapping_abs, core.num.I32.is_negative, core.num.I32.wrapping_neg]) <;> decide))

end Sumcheck.Round

