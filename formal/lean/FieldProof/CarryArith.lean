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

theorem value_FOUR_R_SPREAD : value ultrahonk_core.field.mont.FOUR_R_SPREAD = 4 * r := by
  rw [value_eq]; unfold limb ultrahonk_core.field.mont.FOUR_R_SPREAD r; simp

/-- Limbs 0 to 7 of `FOUR_R_SPREAD` are in `[2^29 - 1, 2^30)`; limb 8 is at least limb 8 of
`TWO_R` and below `2^29`. -/
theorem limbs_FOUR_R_SPREAD :
    (∀ j < 8, 2^29 - 1 ≤ limb ultrahonk_core.field.mont.FOUR_R_SPREAD j ∧ limb ultrahonk_core.field.mont.FOUR_R_SPREAD j < 2^30) ∧
    limb ultrahonk_core.field.mont.TWO_R 8 ≤ limb ultrahonk_core.field.mont.FOUR_R_SPREAD 8 ∧ limb ultrahonk_core.field.mont.FOUR_R_SPREAD 8 < 2^29 := by
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · unfold limb ultrahonk_core.field.mont.FOUR_R_SPREAD; interval_cases j <;> simp
  · unfold limb ultrahonk_core.field.mont.FOUR_R_SPREAD ultrahonk_core.field.mont.TWO_R; simp
  · unfold limb ultrahonk_core.field.mont.FOUR_R_SPREAD; simp

theorem r_lt : r < 2^254 := by unfold r; norm_num

/-! ## Reduced forms -/

theorem valid_limb8 (a : Array U32 9#usize) (ha : Valid a) : limb a 8 ≤ 6342812 := by
  have h1 := limb8_le a
  have h2 := ha.2
  unfold r at h2
  omega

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

namespace Carry

theorem add_lazy_loop_spec (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Limbs29 b) :
    ultrahonk_core.field.mont.add_lazy_loop a b (Array.repeat 9#usize 0#u32) 0#usize ⦃ s =>
      ∀ j < 9, limb s j = limb a j + limb b j ⦄ := by
  unfold ultrahonk_core.field.mont.add_lazy_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.val)
    (inv := fun (s, i) => i.val ≤ 9 ∧ ∀ j < i.val, limb s j = limb a j + limb b j)
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    unfold ultrahonk_core.field.mont.add_lazy_loop.body ultrahonk_core.field.mont.N
    step*
    · have hi9 : i.val < 9 := by scalar_tac
      have hal := ha i.val hi9
      have hbl := hb i.val hi9
      rw [i4_post, a1_post]
      refine ⟨by omega, limb_fill _ _ _ _ hi9 hs ?_, by omega⟩
      rw [i3_post, core.num.U32.wrapping_add_val_eq, i1_post, i2_post, getElem_limb,
        getElem_limb]
      simp only [size32]
      omega
    all_goals
      have : i.val = 9 := by scalar_tac
      rw [this] at hs; exact hs
  · simp

theorem sub_lazy_loop_spec (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Valid b) :
    ultrahonk_core.field.mont.sub_lazy_loop a b (Array.repeat 9#usize 0#u32) 0#usize ⦃ s =>
      ∀ j < 9, limb s j + limb b j = limb a j + limb ultrahonk_core.field.mont.FOUR_R_SPREAD j ⦄ := by
  have h8 := valid_limb8 b hb
  obtain ⟨hF, hF8, _⟩ := limbs_FOUR_R_SPREAD
  have hT8 : limb ultrahonk_core.field.mont.TWO_R 8 = 6342812 := by unfold limb ultrahonk_core.field.mont.TWO_R; simp
  unfold ultrahonk_core.field.mont.sub_lazy_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.val)
    (inv := fun (s, i) => i.val ≤ 9 ∧
      ∀ j < i.val, limb s j + limb b j = limb a j + limb ultrahonk_core.field.mont.FOUR_R_SPREAD j)
  · rintro ⟨s, i⟩ ⟨hi, hs⟩
    unfold ultrahonk_core.field.mont.sub_lazy_loop.body ultrahonk_core.field.mont.N
    step*
    · have hi9 : i.val < 9 := by scalar_tac
      have hal := ha i.val hi9
      have hbl := hb.1 i.val hi9
      have hge : limb b i ≤ limb ultrahonk_core.field.mont.FOUR_R_SPREAD i ∧ limb ultrahonk_core.field.mont.FOUR_R_SPREAD i < 2^30 := by
        by_cases e : i.val < 8
        · have := hF i.val e; omega
        · have e' : i.val = 8 := by omega
          rw [e']; omega
      rw [i6_post, a1_post]
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      by_cases e : j = i.val
      · subst e
        rw [limb_set_eq _ _ _ hi9, i5_post, core.num.U32.wrapping_add_val_eq, i4_post,
          core.num.U32.wrapping_sub_val_eq, i1_post, i2_post, i3_post, getElem_limb,
          getElem_limb, getElem_limb]
        simp only [size32]
        omega
      · rw [limb_set_ne _ _ _ _ e]; exact hs j (by omega)
    all_goals
      have : i.val = 9 := by scalar_tac
      rw [this] at hs; exact hs
  · simp

end Carry

/-- `a + b` with no carry: limbs below `2^30`, the exact sum. -/
theorem add_lazy_spec (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Limbs29 b) :
    ultrahonk_core.field.mont.add_lazy a b ⦃ c => (∀ j < 9, limb c j < 2^30) ∧ value c = value a + value b ⦄ := by
  unfold ultrahonk_core.field.mont.add_lazy
  apply WP.spec_mono (add_lazy_loop_spec a b ha hb)
  intro s hs
  refine ⟨fun j hj => by have := ha j hj; have := hb j hj; rw [hs j hj]; omega, ?_⟩
  have := valN_add_of a (Array.repeat 9#usize 0#u32) s b 9 fun j hj => by
    rw [hs j hj, limb_repeat _ _ hj]; rfl
  have h0 : valN (Array.repeat 9#usize 0#u32) 9 = 0 := by
    simp [valN, limb_repeat]
    intro j hj; rw [limb_repeat _ _ hj]; rfl
  unfold value; omega

/-- `a - b + 4r` with no borrow: limbs below `3 * 2^29`. -/
theorem sub_lazy_spec (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Valid b) :
    ultrahonk_core.field.mont.sub_lazy a b ⦃ c =>
      (∀ j < 9, limb c j < 3 * 2^29) ∧ value c + value b = value a + 4 * r ⦄ := by
  have h8 := valid_limb8 b hb
  obtain ⟨hF, hF8, hF8'⟩ := limbs_FOUR_R_SPREAD
  unfold ultrahonk_core.field.mont.sub_lazy
  apply WP.spec_mono (sub_lazy_loop_spec a b ha hb)
  intro s hs
  refine ⟨fun j hj => ?_, ?_⟩
  · have := ha j hj
    have := hs j hj
    by_cases e : j < 8
    · have := hF j e; omega
    · have e' : j = 8 := by omega
      subst e'; omega
  · have := valN_add_of a b s ultrahonk_core.field.mont.FOUR_R_SPREAD 9 hs
    rw [← value_FOUR_R_SPREAD]
    exact this
