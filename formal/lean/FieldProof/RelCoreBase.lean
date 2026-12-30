import FieldProof.SumcheckCore
import FieldProof.SumcheckConst
import FieldProof.ClaimsBase
import FieldProof.SumcheckDefs
/-! Field specs of the `Fr`, `Sum` and `Difference` operations that `ultrahonk_core::relations`
uses. Each spec carries the field value as a ghost argument, so `step*` builds the value of a
whole function. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel.Core
open Sumcheck Sumcheck.Round

/-- A reduced `Fr` holding `x`. -/
def FV (a : A9) (x : F) : Prop := Valid a ∧ fv a = x

end Rel.Core
