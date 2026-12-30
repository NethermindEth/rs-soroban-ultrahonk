import FieldProof.PublicInputsRef
import FieldProof.RelCoreBase
/-! Specs of `ultrahonk_core::public_inputs::PublicInputDelta`: it follows the field model `run`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace PublicInputs

open Sumcheck (F fv Rm)
open Sumcheck.Round (A9)
open Rel.Core (FV)

/-- The big-endian number of 32 bytes is below `2^256`. -/
theorem beNum_lt (w : Array U8 32#usize) : Consistency.Core.beNum w < 2^256 := by
  have hw : ∀ k < 4, Sumcheck.beWord w k < 2^64 := by
    intro k _
    have hb : ∀ j : ℕ, ((w.val[j]!) : U8).val < 256 := fun j => by scalar_tac
    simp only [Sumcheck.beWord]
    have := hb (24 - 8 * k); have := hb (24 - 8 * k + 1); have := hb (24 - 8 * k + 2)
    have := hb (24 - 8 * k + 3); have := hb (24 - 8 * k + 4); have := hb (24 - 8 * k + 5)
    have := hb (24 - 8 * k + 6); have := hb (24 - 8 * k + 7)
    omega
  unfold Consistency.Core.beNum
  have := hw 0 (by omega); have := hw 1 (by omega); have := hw 2 (by omega)
  have := hw 3 (by omega)
  omega

/-- `Fr::from_array w` holds the big-endian number of `w`. -/
theorem from_array_v (w : Array U8 32#usize) :
    ultrahonk_core.field.Fr.from_array w ⦃ f => FV f (Consistency.Core.beNum w : F) ⦄ := by
  unfold ultrahonk_core.field.Fr.from_array
  step with Sumcheck.from_be_bytes_spec w as ⟨l, hl, hv⟩
  have hlv : value l = Consistency.Core.beNum w := by rw [hv]; rfl
  step with Products.to_mont_spec l hl (by rw [hlv]; exact beNum_lt w) as ⟨c, hc, hm⟩
  exact ⟨hc, Sumcheck.fv_of_modEq c _ (by rwa [hlv] at hm)⟩

end PublicInputs
