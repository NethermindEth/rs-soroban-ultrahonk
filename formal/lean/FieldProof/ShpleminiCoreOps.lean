import FieldProof.ShpleminiDefs
import FieldProof.RelCoreOps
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

/-- The zero test of an `Fr`. -/
theorem fzero_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.is_zero a ⦃ z => (z = true ↔ x = 0) ⦄ :=
  spec_mono (fr_is_zero a ha.1) fun z hz => by rw [hz, ha.2]

theorem w64_val (x k : ℕ) : (w64 x k).val = x / 2 ^ (64 * k) % 2 ^ 64 := by
  unfold w64; rfl

/-- `Plain::to_words` gives the host words of the held element. -/
theorem to_words_v (a : A9) (x : F) (ha : PV a x) :
    ultrahonk_core.field.Plain.to_words a ⦃ w => w = wordsOf x ⦄ := by
  unfold ultrahonk_core.field.Plain.to_words
  step with canonical_spec a ha.1 as ⟨c, hc, hcv⟩
  have hlt : value c < 2^256 := by
    rw [hcv]; have := Claims.lt_r_of_mod (value a); have := Library.r_lt; omega
  apply spec_mono (to_words_spec c hc hlt)
  intro w hw
  have hx : value c = x.val := by
    rw [hcv, ← ha.2]; unfold pv; rw [ZMod.val_natCast]
  rw [hx] at hw
  obtain ⟨w0, w1, w2, w3, hl⟩ := List.length_eq_four.mp (show w.val.length = 4 by simp)
  have e : w0.val + w1.val * 2^64 + w2.val * 2^128 + w3.val * 2^192 = x.val := by
    rw [← hw, hl]; simp [Finset.sum_range_succ]
  have b0 : w0.val < 2^64 := by scalar_tac
  have b1 : w1.val < 2^64 := by scalar_tac
  have b2 : w2.val < 2^64 := by scalar_tac
  have b3 : w3.val < 2^64 := by scalar_tac
  have c0 : w0 = w64 x.val 0 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c1 : w1 = w64 x.val 1 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c2 : w2 = w64 x.val 2 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c3 : w3 = w64 x.val 3 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  apply Std.Array.ext
  rw [hl, c0, c1, c2, c3]; rfl

/-! ### `Fr::dot_slices` -/

end Shplemini.Core
