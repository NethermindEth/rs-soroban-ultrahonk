import FieldProof.PublicInputsDefs
import FieldProof.SumcheckRef
/-! The field facts behind the public-input delta: the core's check of the hint against
develop's Fermat inverse. -/

namespace PublicInputs

open Sumcheck (F)

/-- The core's result: the numerator times the hint, if the hint inverts the denominator. -/
noncomputable def coreDelta (N D h : F) : Option F := if D * h = 1 then some (N * h) else none

/-- develop's result: `None` on a zero denominator, else the numerator times `D^(r-2)`. -/
noncomputable def refDelta (N D : F) : Option F := if D = 0 then none else some (N * D ^ (r - 2))

end PublicInputs
