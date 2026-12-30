import FieldProof.CarryBase
/-! Constants, modular addition and subtraction, the canonical form, and the lazy sum and
difference of the field kernel. -/
set_option linter.all false
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Carry

/-! ## Constants -/

theorem limbs29_MODULUS : Limbs29 ultrahonk_core.field.mont.MODULUS := by
  intro j hj; unfold limb ultrahonk_core.field.mont.MODULUS; interval_cases j <;> simp

theorem value_MODULUS : value ultrahonk_core.field.mont.MODULUS = r := by
  rw [value_eq]; unfold limb ultrahonk_core.field.mont.MODULUS r; simp

/-! ## Reduced forms -/

end Carry

open Carry

/-- `is_canonical` tests `value a < r`. -/
theorem is_canonical_spec (a : Array U32 9#usize) (ha : Limbs29 a) :
    ultrahonk_core.field.mont.is_canonical a ⦃ b => (b = true ↔ value a < r) ⦄ := by
  unfold ultrahonk_core.field.mont.is_canonical
  step with sbb_spec a ultrahonk_core.field.mont.MODULUS ha limbs29_MODULUS as ⟨d, c, hd, hc, hv⟩
  have := value_lt d hd
  have := value_lt a ha
  rw [value_MODULUS] at hv
  simp only [WP.spec_ok, decide_eq_true_eq]
  constructor
  · intro h
    have : c.val = 1 := by rw [h]; rfl
    omega
  · intro h
    have : c.val = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h' | h'
      · omega
      · exact h'
    exact UScalar.eq_of_val_eq this

