import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
/-! What the round functions of `ultrahonk_core::sumcheck` compute, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Round

/-- `2^261` is a unit of the field. -/
theorem rm_ne : Rm ≠ 0 := by
  unfold Rm
  apply pow_ne_zero
  intro h
  have : ((2 : ℕ) : F) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  unfold r at this; omega

/-- A Montgomery product `c * 2^261 ≡ x` holds `x / 2^261`. -/
theorem cast_mont {c x : ℕ} (h : c * 2^261 ≡ x [MOD r]) : (c : F) = (x : F) * Rm⁻¹ := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  rw [← e, show (2 : F)^261 = Rm from rfl, mul_assoc, mul_inv_cancel₀ rm_ne, mul_one]

/-- An array of nine limbs. -/
abbrev A9 := Array U32 9#usize

/-- A factor operand: limbs below `3 * 2^29` and value at most `k r`. -/
def Fac (k : ℕ) (b : A9) : Prop := (∀ j < 9, limb b j < 3 * 2^29) ∧ value b ≤ k * r

/-- The field element of a value that is zero modulo `r`. -/
theorem cast_zero_iff (n : ℕ) : n % r = 0 ↔ (n : F) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- An `Fr` holds zero exactly when its value is zero in the field. -/
theorem fv_eq_zero_iff (a : A9) : fv a = 0 ↔ (value a : F) = 0 := by
  unfold fv
  simp [rm_ne]

/-- `pv c = pv a * fv b` gives `fv c = fv a * fv b`. -/
theorem fv_of_pv {a b c : A9} (h : pv c = pv a * fv b) : fv c = fv a * fv b := by
  unfold fv pv at *; rw [h]; ring

/-- `mont_mul` of `a` with limbs below `2^30` and a factor `b`, product at most `24 r^2`. -/
theorem mul_spec (a b : A9) (ha : ∀ j < 9, limb a j < 2^30) (hb : ∀ j < 9, limb b j < 3 * 2^29)
    (hab : value a * value b ≤ 24 * r^2) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ pv c = pv a * fv b ⦄ := by
  apply spec_mono (Products.mont_mul_sum_diff a b ha hb hab)
  rintro c ⟨hc, e⟩
  refine ⟨hc, ?_⟩
  unfold pv fv
  rw [cast_mont e]; push_cast; ring

/-- The zero test of a reduced `Fr`, in the field. -/
theorem fr_is_zero (a : A9) (ha : Valid a) :
    ultrahonk_core.field.Fr.is_zero a ⦃ z => (z = true ↔ fv a = 0) ⦄ := by
  unfold ultrahonk_core.field.Fr.is_zero
  apply spec_mono (_root_.is_zero_spec a ha)
  intro z hz
  rw [hz, fv_eq_zero_iff, cast_zero_iff]

/-- `unsigned_abs` of a literal, step by step. -/
macro "uabs" : tactic => `(tactic| ((simp [core.num.I32.unsigned_abs,
  core.num.I32.wrapping_abs, core.num.I32.is_negative, core.num.I32.wrapping_neg]) <;> decide))

/-- A sum or reduced operand: limbs below `2^30`, value below `4r`. -/
def Lz (a : A9) : Prop := (∀ j < 9, limb a j < 2^30) ∧ value a < 4 * r

/-- A reduced operand is a sum operand. -/
theorem lz_of_valid {a : A9} (ha : Valid a) : Lz a :=
  ⟨fun j hj => by have := ha.1 j hj; omega, by have := ha.2; omega⟩

/-- A sum operand is a factor of bound `6`. -/
theorem fac6_of_lz {a : A9} (ha : Lz a) : Fac 6 a :=
  ⟨fun j hj => by have := ha.1 j hj; omega, by have := ha.2; omega⟩

/-- `mont_mul` of a sum operand `a` and a factor `b` of bound `6`, in the field. -/
theorem mul_lz (a b : A9) (ha : Lz a) (hb : Fac 6 b) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ pv c = pv a * fv b ⦄ :=
  mul_spec a b ha.1 hb.1 (by
    have := Nat.mul_le_mul ha.2.le hb.2
    have : 4 * r * (6 * r) = 24 * r^2 := by ring
    omega)

/-- `Fr::ONE` is reduced and holds one. -/
theorem one_spec : Valid ultrahonk_core.field.Fr.ONE ∧ fv ultrahonk_core.field.Fr.ONE = 1 := by
  unfold ultrahonk_core.field.Fr.ONE
  refine ⟨⟨Products.limbs29_R, ?_⟩, ?_⟩
  · rw [Products.value_R]; have := Claims.lt_r_of_mod (2^261); omega
  · unfold fv; rw [Products.value_R]; push_cast [ZMod.natCast_mod]
    exact mul_inv_cancel₀ rm_ne

end Sumcheck.Round

