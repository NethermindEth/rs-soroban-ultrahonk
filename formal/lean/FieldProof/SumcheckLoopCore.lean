import FieldProof.ClaimsBase
import FieldProof.SumcheckDefs
import FieldProof.SumcheckRef
import FieldProof.SumcheckConst
import FieldProof.SumcheckCore
/-! What `ultrahonk_core::sumcheck::{verify_rounds, verify_final}` compute, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Loop

open Round

theorem plain_zero_spec : Valid ultrahonk_core.field.Plain.ZERO ∧
    pv ultrahonk_core.field.Plain.ZERO = 0 := by
  unfold ultrahonk_core.field.Plain.ZERO
  obtain ⟨h, e⟩ := valid_ZERO
  exact ⟨h, by rw [pv, e]; simp⟩

end Sumcheck.Loop
