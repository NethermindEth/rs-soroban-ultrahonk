import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
import FieldProof.RelCoreBase
import FieldProof.SumcheckLoopCore
import FieldProof.PublicInputsCore
/-! Field specs of the `Plain` operations, array writes and `Fr::dot_slices` that
`ultrahonk_core::shplemini` uses. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- A reduced `Plain` holding `x`. -/
def PV (a : A9) (x : F) : Prop := Valid a ∧ pv a = x

@[step] theorem to_plain_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.to_plain a ⦃ c => PV c x ⦄ :=
  spec_mono (Sumcheck.Loop.to_plain_spec a ha.1) fun c ⟨hc, e⟩ => ⟨hc, by rw [e, ha.2]⟩

/-! ### `Fr::dot_slices` -/

end Shplemini.Core
