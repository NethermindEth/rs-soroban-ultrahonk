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

/-- The form below `r` of a reduced value. -/
theorem canonical_spec (a : Array U32 9#usize) (ha : Valid a) :
    ultrahonk_core.field.mont.canonical a ⦃ c => Limbs29 c ∧ value c = value a % r ⦄ := by
  unfold ultrahonk_core.field.mont.canonical
  apply WP.spec_mono (sub_if_ge_spec a ultrahonk_core.field.mont.MODULUS ha.1 limbs29_MODULUS)
  rintro d ⟨h1, h2⟩
  have := ha.2
  rw [value_MODULUS] at h2
  refine ⟨h1, ?_⟩
  split at h2
  · rw [h2]
    have : value a = (value a - r) + r * 1 := by omega
    conv_rhs => rw [this]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [h2, Nat.mod_eq_of_lt (by omega)]

