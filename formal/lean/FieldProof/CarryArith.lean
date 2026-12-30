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

theorem limbs29_TWO_R : Limbs29 ultrahonk_core.field.mont.TWO_R := by
  intro j hj; unfold limb ultrahonk_core.field.mont.TWO_R; interval_cases j <;> simp

theorem value_MODULUS : value ultrahonk_core.field.mont.MODULUS = r := by
  rw [value_eq]; unfold limb ultrahonk_core.field.mont.MODULUS r; simp

theorem value_TWO_R : value ultrahonk_core.field.mont.TWO_R = 2 * r := by
  rw [value_eq]; unfold limb ultrahonk_core.field.mont.TWO_R r; simp

theorem r_lt : r < 2^254 := by unfold r; norm_num

/-! ## Reduced forms -/

end Carry

open Carry

/-- `a + b`: the result is reduced and congruent to the sum. -/
theorem add_spec (a b : Array U32 9#usize) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.mont.add a b ⦃ c => Valid c ∧ value c ≡ value a + value b [MOD r] ⦄ := by
  unfold ultrahonk_core.field.mont.add
  apply WP.spec_bind (adc_spec a b ha.1 hb.1)
  rintro s ⟨h1, c, hc, h2⟩
  apply WP.spec_mono (sub_if_ge_spec s ultrahonk_core.field.mont.TWO_R h1 limbs29_TWO_R)
  rintro d ⟨h5, h6⟩
  have := value_lt s h1
  have := ha.2
  have := hb.2
  have := r_lt
  have hs : value s = value a + value b := by omega
  rw [value_TWO_R, hs] at h6
  split at h6
  · refine ⟨⟨h5, by omega⟩, ?_⟩
    have : value a + value b = value d + r * 2 := by omega
    rw [this]; simp [Nat.ModEq]
  · exact ⟨⟨h5, by omega⟩, by rw [h6]⟩

namespace Carry

/-- The mask loop of `sub`: `TWO_R` limb-wise and-ed with `mask`. -/
theorem sub_loop_spec (mask : U32) :
    ultrahonk_core.field.mont.sub_loop mask (Array.repeat 9#usize 0#u32) 0#usize ⦃ m =>
      ∀ j < 9, limb m j = limb ultrahonk_core.field.mont.TWO_R j &&& mask.val ⦄ := by
  unfold ultrahonk_core.field.mont.sub_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.val)
    (inv := fun (m, i) => i.val ≤ 9 ∧ ∀ j < i.val, limb m j = limb ultrahonk_core.field.mont.TWO_R j &&& mask.val)
  · rintro ⟨m, i⟩ ⟨hi, hm⟩
    unfold ultrahonk_core.field.mont.sub_loop.body ultrahonk_core.field.mont.N
    step*
    · have hi9 : i.val < 9 := by scalar_tac
      rw [i3_post, a_post]
      refine ⟨by omega, limb_fill _ _ _ _ hi9 hm ?_, by omega⟩
      rw [i2_post, UScalar.val_and, i1_post, getElem_limb]
    all_goals
      have : i.val = 9 := by scalar_tac
      rw [this] at hm; exact hm
  · simp

end Carry

/-- `a - b`: the result is reduced and `value c + value b ≡ value a`. -/
theorem sub_spec (a b : Array U32 9#usize) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.mont.sub a b ⦃ c => Valid c ∧ value c + value b ≡ value a [MOD r] ⦄ := by
  unfold ultrahonk_core.field.mont.sub
  step with sbb_spec a b ha.1 hb.1 as ⟨d, c, hd, hc, hv⟩
  step as ⟨mask, hmask⟩
  have hmv := neg_borrow c hc
  rw [← hmask] at hmv
  step with sub_loop_spec as ⟨m, hm⟩
  have := value_lt d hd
  have := ha.2
  have := hb.2
  have := r_lt
  have hcases : (c.val = 0 ∧ value m = 0) ∨ (c.val = 1 ∧ value m = 2 * r) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
    · left
      refine ⟨h, ?_⟩
      have e : ∀ j < 9, limb m j = limb (Array.repeat 9#usize 0#u32) j := by
        intro j hj
        rw [hm j hj, limb_repeat _ _ hj, hmv, if_pos h]
        simp
      rw [value, valN_congr _ _ _ e]
      simp [valN, limb_repeat]
      intro j hj; rw [limb_repeat _ _ hj]; rfl
    · right
      refine ⟨h, ?_⟩
      have e : ∀ j < 9, limb m j = limb ultrahonk_core.field.mont.TWO_R j := by
        intro j hj
        rw [hm j hj]
        have hl := limbs29_TWO_R j hj
        rw [hmv, if_neg (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
      rw [value, valN_congr _ _ _ e, ← value, value_TWO_R]
  have hm29 : Limbs29 m := by
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩
    · intro j hj
      rw [hm j hj, hmv, if_pos h]
      simp
    · intro j hj
      rw [hm j hj]
      exact lt_of_le_of_lt Nat.and_le_left (limbs29_TWO_R j hj)
  apply WP.spec_mono (adc_spec d m hd hm29)
  rintro s ⟨hs, c', hc', hv'⟩
  have := value_lt s hs
  rcases hcases with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h'] at hv'
    rw [h] at hv
    have : c' = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc' with h | h
      · exact h
      · rw [h] at hv'; omega
    subst this
    refine ⟨⟨hs, by omega⟩, ?_⟩
    have : value s + value b = value a := by linarith
    unfold Nat.ModEq; rw [this]
  · rw [h'] at hv'
    rw [h] at hv
    have : c' = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc' with h | h
      · rw [h] at hv'; omega
      · exact h
    subst this
    refine ⟨⟨hs, by omega⟩, ?_⟩
    have : value s + value b = value a + r * 2 := by omega
    rw [this]; simp [Nat.ModEq]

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

