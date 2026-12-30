import FieldProof.CarryArith
/-! Field equality, the zero test and the small-factor scaling of the field kernel. -/
set_option linter.all false
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Carry

theorem value_eq_zero_iff (a : Array U32 9#usize) : value a = 0 ↔ ∀ j < 9, limb a j = 0 := by
  rw [value_eq]
  constructor
  · intro h j hj; interval_cases j <;> omega
  · intro h
    rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega)]
    rfl

end Carry

open Carry

