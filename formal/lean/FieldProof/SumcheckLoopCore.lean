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

abbrev A9 := Array U32 9#usize

theorem plain_zero_spec : Valid ultrahonk_core.field.Plain.ZERO ∧
    pv ultrahonk_core.field.Plain.ZERO = 0 := by
  unfold ultrahonk_core.field.Plain.ZERO
  obtain ⟨h, e⟩ := valid_ZERO
  exact ⟨h, by rw [pv, e]; simp⟩

/-- `to_plain` keeps the field element. -/
theorem to_plain_spec (a : A9) (ha : Valid a) :
    ultrahonk_core.field.Fr.to_plain a ⦃ c => Valid c ∧ pv c = fv a ⦄ := by
  unfold ultrahonk_core.field.Fr.to_plain
  step with Products.from_mont_spec a ha as ⟨c, hc, hlt, e⟩
  refine ⟨⟨hc, by omega⟩, ?_⟩
  unfold pv fv
  have e' := (Claims.modEq_iff_cast _ _).mp e
  push_cast at e'
  exact (eq_mul_inv_iff_mul_eq₀ rm_ne).mpr (by unfold Rm; exact e')

end Sumcheck.Loop
