import FieldProof.Mathlib
import FieldProof.Defs
/-! Limb lemmas and the carry chains `adc`, `sbb`, `sub_if_ge` of the field kernel. -/
set_option linter.all false
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Carry

@[step] theorem MASK32_spec : ultrahonk_core.field.mont.MASK32 ⦃ m => m.val = 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.MASK32 ultrahonk_core.field.mont.W
  step*

@[step] theorem MASK_spec : ultrahonk_core.field.mont.MASK ⦃ m => m.val = 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.MASK
  apply WP.spec_bind MASK32_spec
  intro m hm
  simp [UScalar.cast_val_eq, hm]

theorem getElem_limb (a : Array U32 9#usize) (i : ℕ) (h : i < a.val.length) :
    (a.val[i]).val = limb a i := by
  unfold limb; rw [getElem!_pos a.val i h]

/-- The nine-term expansion of `value`. -/
theorem value_eq (a : Array U32 9#usize) : value a = limb a 0 + limb a 1 * 2^29 +
    limb a 2 * 2^58 + limb a 3 * 2^87 + limb a 4 * 2^116 + limb a 5 * 2^145 +
    limb a 6 * 2^174 + limb a 7 * 2^203 + limb a 8 * 2^232 := by
  simp [value, valN, Finset.sum_range_succ]

theorem limb8_le (a : Array U32 9#usize) : limb a 8 * 2^232 ≤ value a := by
  rw [value_eq]; omega

end Carry

open Carry

/-! ## Carry chains -/
