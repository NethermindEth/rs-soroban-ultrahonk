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

theorem size32 : UScalar.size .U32 = 2^32 := by simp [U32.size, U32.numBits]
theorem size64 : UScalar.size .U64 = 2^64 := by simp [U64.size, U64.numBits]

/-- `0 - c` for a borrow `c`: zero or all ones. -/
theorem neg_borrow (c : U32) (h : c.val ≤ 1) :
    (core.num.U32.wrapping_sub 0#u32 c).val = if c.val = 0 then 0 else 2^32 - 1 := by
  rw [core.num.U32.wrapping_sub_val_eq, size32]
  split <;> simp <;> omega

theorem limb_set_ne (a : Array U32 9#usize) (i : Usize) (x : U32) (j : ℕ) (h : j ≠ i.val) :
    limb (a.set i x) j = limb a j := by
  unfold limb
  have := Array.getElem!_Nat_set_ne a i j x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  rw [this]

theorem limb_set_eq (a : Array U32 9#usize) (i : Usize) (x : U32) (h : i.val < 9) :
    limb (a.set i x) i.val = x.val := by
  unfold limb; simp [h]

theorem limb_repeat (x : U32) (j : ℕ) (h : j < 9) : limb (Array.repeat 9#usize x) j = x.val := by
  unfold limb; simp [Array.repeat]
  interval_cases j <;> rfl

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

/-- The next limb of an array that a loop fills upwards. -/
theorem limb_fill (a : Array U32 9#usize) (i : Usize) (x : U32) (f : ℕ → ℕ)
    (hi : i.val < 9) (h : ∀ j < i.val, limb a j = f j) (hx : x.val = f i.val) :
    ∀ j < i.val + 1, limb (a.set i x) j = f j := by
  intro j hj
  by_cases e : j = i.val
  · subst e; rw [limb_set_eq _ _ _ hi, hx]
  · rw [limb_set_ne _ _ _ _ e]; exact h j (by omega)

theorem norm_set (s : Array U32 9#usize) (i : Usize) (x : U32) (hi : i.val < 9)
    (hs : ∀ j < i.val, limb s j < 2^29) (hx : x.val < 2^29) :
    ∀ j < i.val + 1, limb (s.set i x) j < 2^29 := by
  intro j hj
  by_cases h : j = i.val
  · subst h; rw [limb_set_eq _ _ _ hi]; exact hx
  · rw [limb_set_ne _ _ _ _ h]; exact hs j (by omega)

/-- Limb-wise `c + b = a + d` gives the same for the values. -/
theorem valN_add_of (a b c d : Array U32 9#usize) (n : ℕ)
    (h : ∀ j < n, limb c j + limb b j = limb a j + limb d j) :
    valN c n + valN b n = valN a n + valN d n := by
  induction n with
  | zero => simp [valN]
  | succ n ih =>
    rw [valN_succ, valN_succ, valN_succ, valN_succ]
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h n (by omega)
    linear_combination h1 + 2^(29*n) * h2

/-- Digits below `2^29` are unique. -/
theorem limbs_eq_of_valN (a b : Array U32 9#usize) (n : ℕ)
    (ha : ∀ j < n, limb a j < 2^29) (hb : ∀ j < n, limb b j < 2^29)
    (h : valN a n = valN b n) : ∀ j < n, limb a j = limb b j := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [valN_succ, valN_succ] at h
    have h1 := valN_lt a n fun j hj => ha j (by omega)
    have h2 := valN_lt b n fun j hj => hb j (by omega)
    have hp : 0 < 2^(29*n) := by positivity
    have e1 : (valN a n + limb a n * 2^(29*n)) % 2^(29*n) = valN a n := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    have e2 : (valN b n + limb b n * 2^(29*n)) % 2^(29*n) = valN b n := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
    have hl : valN a n = valN b n := by rw [← e1, ← e2, h]
    have ht : limb a n = limb b n := by
      rw [hl] at h
      exact Nat.eq_of_mul_eq_mul_right hp (by omega)
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact ih (fun j hj => ha j (by omega)) (fun j hj => hb j (by omega)) hl j hj
    · rw [hj]; exact ht

end Carry

open Carry

/-! ## Carry chains -/

theorem adc_spec (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Limbs29 b) :
    ultrahonk_core.field.mont.adc a b ⦃ s => Limbs29 s ∧ ∃ c ≤ 1, value s + c * 2^261 = value a + value b ⦄ := by
  unfold ultrahonk_core.field.mont.adc ultrahonk_core.field.mont.adc_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.2.val)
    (inv := fun (s, c, i) => i.val ≤ 9 ∧ c.val ≤ 1 ∧ (∀ j < i.val, limb s j < 2^29) ∧
      valN s i.val + c.val * 2^(29*i.val) = valN a i.val + valN b i.val)
  · rintro ⟨s, c, i⟩ ⟨hi, hc, hs, hv⟩
    unfold ultrahonk_core.field.mont.adc_loop.body ultrahonk_core.field.mont.N ultrahonk_core.field.mont.W
    step*
    · have hi9 : i.val < 9 := by scalar_tac
      have hal := ha i.val hi9
      have hbl := hb i.val hi9
      have e1 : i1.val = limb a i := by rw [i1_post, getElem_limb]
      have e2 : i2.val = limb b i := by rw [i2_post, getElem_limb]
      have et : t.val = limb a i + limb b i + c.val := by
        rw [t_post, i3_post]; simp [U32.size, U32.numBits, e1, e2]; omega
      have e5 : i5.val = t.val % 2^29 := by
        rw [i5_post]; simp [i4_post]; exact Nat.and_two_pow_sub_one_eq_mod _ 29
      have ec : carry1.val = t.val / 2^29 := by rw [carry1_post, Nat.shiftRight_eq_div_pow]
      rw [i6_post, a1_post]
      refine ⟨by omega, by omega, norm_set s i i5 hi9 hs (by omega), ?_, by omega⟩
      rw [valN_succ, valN_succ, valN_succ, valN_set, limb_set_eq _ _ _ hi9]
      have h3 : 2^(29*(i.val+1)) = 2^29 * 2^(29*i.val) := by ring
      have hd : i5.val + 2^29 * carry1.val = limb a i + limb b i + c.val := by omega
      rw [h3]
      linear_combination hv + 2^(29*i.val) * hd
    · have : i.val = 9 := by scalar_tac
      rw [this] at hs hv
      exact ⟨hs, c.val, hc, by simpa [value] using hv⟩
  · simp [valN]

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
