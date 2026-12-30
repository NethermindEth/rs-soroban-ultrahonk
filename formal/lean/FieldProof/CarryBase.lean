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

theorem limb_set_ne (a : Array U32 9#usize) (i : Usize) (x : U32) (j : ℕ) (h : j ≠ i.val) :
    limb (a.set i x) j = limb a j := by
  unfold limb
  have := Array.getElem!_Nat_set_ne a i j x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  rw [this]

theorem limb_set_eq (a : Array U32 9#usize) (i : Usize) (x : U32) (h : i.val < 9) :
    limb (a.set i x) i.val = x.val := by
  unfold limb; simp [h]

theorem valN_succ (a : Array U32 9#usize) (n : ℕ) :
    valN a (n+1) = valN a n + limb a n * 2^(29*n) := by
  simp [valN, Finset.sum_range_succ]

theorem valN_congr (a b : Array U32 9#usize) (n : ℕ) (h : ∀ j < n, limb a j = limb b j) :
    valN a n = valN b n := by
  unfold valN
  exact Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]

theorem valN_set (a : Array U32 9#usize) (i : Usize) (x : U32) :
    valN (a.set i x) i.val = valN a i.val :=
  valN_congr _ _ _ fun j hj => limb_set_ne _ _ _ _ (by omega)

theorem getElem_limb (a : Array U32 9#usize) (i : ℕ) (h : i < a.val.length) :
    (a.val[i]).val = limb a i := by
  unfold limb; rw [getElem!_pos a.val i h]

theorem valN_lt (a : Array U32 9#usize) (n : ℕ) (h : ∀ j < n, limb a j < 2^29) :
    valN a n < 2^(29*n) := by
  induction n with
  | zero => simp [valN]
  | succ n ih =>
    rw [valN_succ]
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h n (by omega)
    have h3 : 2^(29*(n+1)) = 2^29 * 2^(29*n) := by ring
    rw [h3]; nlinarith [Nat.pos_of_ne_zero (pow_ne_zero (29*n) (two_ne_zero (α := ℕ)))]

theorem value_lt (a : Array U32 9#usize) (h : Limbs29 a) : value a < 2^261 := valN_lt a 9 h

/-- The nine-term expansion of `value`. -/
theorem value_eq (a : Array U32 9#usize) : value a = limb a 0 + limb a 1 * 2^29 +
    limb a 2 * 2^58 + limb a 3 * 2^87 + limb a 4 * 2^116 + limb a 5 * 2^145 +
    limb a 6 * 2^174 + limb a 7 * 2^203 + limb a 8 * 2^232 := by
  simp [value, valN, Finset.sum_range_succ]

theorem limb8_le (a : Array U32 9#usize) : limb a 8 * 2^232 ≤ value a := by
  rw [value_eq]; omega

theorem norm_set (s : Array U32 9#usize) (i : Usize) (x : U32) (hi : i.val < 9)
    (hs : ∀ j < i.val, limb s j < 2^29) (hx : x.val < 2^29) :
    ∀ j < i.val + 1, limb (s.set i x) j < 2^29 := by
  intro j hj
  by_cases h : j = i.val
  · subst h; rw [limb_set_eq _ _ _ hi]; exact hx
  · rw [limb_set_ne _ _ _ _ h]; exact hs j (by omega)

end Carry

open Carry

/-! ## Carry chains -/

theorem sbb_spec (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Limbs29 b) :
    ultrahonk_core.field.mont.sbb a b ⦃ d c => Limbs29 d ∧ c.val ≤ 1 ∧
      value d + value b = value a + c.val * 2^261 ⦄ := by
  unfold ultrahonk_core.field.mont.sbb ultrahonk_core.field.mont.sbb_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.2.val)
    (inv := fun (s, c, i) => i.val ≤ 9 ∧ c.val ≤ 1 ∧ (∀ j < i.val, limb s j < 2^29) ∧
      valN s i.val + valN b i.val = valN a i.val + c.val * 2^(29*i.val))
  · rintro ⟨s, c, i⟩ ⟨hi, hc, hs, hv⟩
    unfold ultrahonk_core.field.mont.sbb_loop.body ultrahonk_core.field.mont.N
    step*
    · have hi9 : i.val < 9 := by scalar_tac
      have hal := ha i.val hi9
      have hbl := hb i.val hi9
      have e1 : i1.val = limb a i := by rw [i1_post, getElem_limb]
      have e2 : i2.val = limb b i := by rw [i2_post, getElem_limb]
      have et : t.val = (limb a i + 2^32 - limb b i - c.val) % 2^32 := by
        rw [t_post, i3_post]; simp [U32.size, U32.numBits, e1, e2]; omega
      have e5 : i5.val = t.val % 2^29 := by
        rw [i5_post]; simp [i4_post]; exact Nat.and_two_pow_sub_one_eq_mod _ 29
      have ec : borrow1.val = t.val / 2^31 := by rw [borrow1_post, Nat.shiftRight_eq_div_pow]
      rw [i6_post, a1_post]
      refine ⟨by omega, by omega, norm_set s i i5 hi9 hs (by omega), ?_, by omega⟩
      rw [valN_succ, valN_succ, valN_succ, valN_set, limb_set_eq _ _ _ hi9]
      have h3 : 2^(29*(i.val+1)) = 2^29 * 2^(29*i.val) := by ring
      have hd : i5.val + limb b i + c.val = limb a i + 2^29 * borrow1.val := by omega
      rw [h3]
      linear_combination hv + 2^(29*i.val) * hd
    · have : i.val = 9 := by scalar_tac
      rw [this] at hs hv
      exact ⟨hs, hc, by simpa [value] using hv⟩
  · simp [valN]

theorem sub_if_ge_spec (a m : Array U32 9#usize) (ha : Limbs29 a) (hm : Limbs29 m) :
    ultrahonk_core.field.mont.sub_if_ge a m ⦃ d => Limbs29 d ∧
      value d = if value m ≤ value a then value a - value m else value a ⦄ := by
  unfold ultrahonk_core.field.mont.sub_if_ge
  step with sbb_spec a m ha hm as ⟨d, c, hd, hc, hv⟩
  have h1 := value_lt d hd
  have h2 := value_lt a ha
  split
  · rename_i h
    have : c.val = 0 := by simp [h]
    simp only [WP.spec_ok]
    refine ⟨hd, ?_⟩
    split <;> omega
  · rename_i h
    have : c.val ≠ 0 := fun h' => h (by scalar_tac)
    simp only [WP.spec_ok]
    refine ⟨ha, ?_⟩
    split <;> omega
