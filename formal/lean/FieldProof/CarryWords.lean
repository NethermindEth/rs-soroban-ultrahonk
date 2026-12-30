import FieldProof.CarryBase
/-! Conversion between 29-bit limbs and 64-bit words, and the column carry of a wide sum. -/
set_option linter.all false
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Carry

theorem u64_size : U64.size = 2^64 := by simp [U64.size, U64.numBits]

theorem shl_mod (m k : ℕ) (hk : k ≤ 64) : m <<< k % 2^64 = (m % 2^(64-k)) * 2^k := by
  rw [Nat.shiftLeft_eq, show (2:ℕ)^64 = 2^(64-k) * 2^k by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right]

/-- An or with a low part that fits below the shift is an addition. -/
theorem or_shl (lo m k : ℕ) (hk : k ≤ 64) (hlo : lo < 2^k) :
    lo ||| m <<< k % 2^64 = lo + (m % 2^(64-k)) * 2^k := by
  rw [shl_mod m k hk, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo]
  omega

theorem mask29 (x : ℕ) : x &&& (2^29 - 1) = x % 2^29 := Nat.and_two_pow_sub_one_eq_mod x 29

theorem cast32_val (x : U64) (h : x.val < 2^32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using h)

theorem cast64_val (x : U32) : (UScalar.cast .U64 x).val = x.val := by
  have : x.val < 2^32 := by scalar_tac
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)

end Carry

open Carry

/-- The limbs of `w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192`. -/
theorem from_words_spec (w : Array U64 4#usize) :
    ultrahonk_core.field.mont.from_words w ⦃ c =>
      Limbs29 c ∧ value c = ∑ i ∈ Finset.range 4, (w.val[i]!).val * 2^(64*i) ⦄ := by
  unfold ultrahonk_core.field.mont.from_words
  step*
  have b0 : w0.val < 2^64 := by scalar_tac
  have b1 : w1.val < 2^64 := by scalar_tac
  have b2 : w2.val < 2^64 := by scalar_tac
  have b3 : w3.val < 2^64 := by scalar_tac
  have e2 : i2.val = w0.val % 2^29 := by
    rw [i2_post, cast32_val _ (by rw [i1_post, UScalar.val_and, i_post, mask29]; omega),
      i1_post, UScalar.val_and, i_post, mask29]
  have e5 : i5.val = w0.val / 2^29 % 2^29 := by
    rw [i5_post, cast32_val _ (by rw [i4_post, UScalar.val_and, i_post, mask29]; omega),
      i4_post, UScalar.val_and, i_post, mask29, i3_post, Nat.shiftRight_eq_div_pow]
  have e8 : i8.val = w0.val / 2^58 + (w1.val % 2^58) * 2^6 := by
    rw [i8_post, UScalar.val_or, i6_post, i7_post, u64_size, Nat.shiftRight_eq_div_pow,
      or_shl _ _ 6 (by omega) (by omega)]
  have e10 : i10.val = w0.val / 2^58 + (w1.val % 2^23) * 2^6 := by
    rw [i10_post, cast32_val _ (by rw [i9_post, UScalar.val_and, i_post, mask29]; omega),
      i9_post, UScalar.val_and, i_post, mask29, e8]
    omega
  have e13 : i13.val = w1.val / 2^23 % 2^29 := by
    rw [i13_post, cast32_val _ (by rw [i12_post, UScalar.val_and, i_post, mask29]; omega),
      i12_post, UScalar.val_and, i_post, mask29, i11_post, Nat.shiftRight_eq_div_pow]
  have e16 : i16.val = w1.val / 2^52 + (w2.val % 2^52) * 2^12 := by
    rw [i16_post, UScalar.val_or, i14_post, i15_post, u64_size, Nat.shiftRight_eq_div_pow,
      or_shl _ _ 12 (by omega) (by omega)]
  have e18 : i18.val = w1.val / 2^52 + (w2.val % 2^17) * 2^12 := by
    rw [i18_post, cast32_val _ (by rw [i17_post, UScalar.val_and, i_post, mask29]; omega),
      i17_post, UScalar.val_and, i_post, mask29, e16]
    omega
  have e21 : i21.val = w2.val / 2^17 % 2^29 := by
    rw [i21_post, cast32_val _ (by rw [i20_post, UScalar.val_and, i_post, mask29]; omega),
      i20_post, UScalar.val_and, i_post, mask29, i19_post, Nat.shiftRight_eq_div_pow]
  have e24 : i24.val = w2.val / 2^46 + (w3.val % 2^46) * 2^18 := by
    rw [i24_post, UScalar.val_or, i22_post, i23_post, u64_size, Nat.shiftRight_eq_div_pow,
      or_shl _ _ 18 (by omega) (by omega)]
  have e26 : i26.val = w2.val / 2^46 + (w3.val % 2^11) * 2^18 := by
    rw [i26_post, cast32_val _ (by rw [i25_post, UScalar.val_and, i_post, mask29]; omega),
      i25_post, UScalar.val_and, i_post, mask29, e24]
    omega
  have e29 : i29.val = w3.val / 2^11 % 2^29 := by
    rw [i29_post, cast32_val _ (by rw [i28_post, UScalar.val_and, i_post, mask29]; omega),
      i28_post, UScalar.val_and, i_post, mask29, i27_post, Nat.shiftRight_eq_div_pow]
  have e31 : i31.val = w3.val / 2^40 := by
    rw [i31_post, cast32_val _ (by rw [i30_post, Nat.shiftRight_eq_div_pow]; omega), i30_post,
      Nat.shiftRight_eq_div_pow]
  have hl : ∀ j < 9, limb (Array.make 9#usize [i2, i5, i10, i13, i18, i21, i26, i29, i31])
      j = [i2.val, i5.val, i10.val, i13.val, i18.val, i21.val, i26.val, i29.val, i31.val][j]! := by
    intro j hj; interval_cases j <;> rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hl j hj]
    interval_cases j <;> simp <;> omega
  · rw [value_eq, hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega),
      hl 4 (by omega), hl 5 (by omega), hl 6 (by omega), hl 7 (by omega), hl 8 (by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have g0 : (w.val[0]!).val = w0.val := by rw [w0_post, getElem!_pos]
    have g1 : (w.val[1]!).val = w1.val := by rw [w1_post, getElem!_pos]
    have g2 : (w.val[2]!).val = w2.val := by rw [w2_post, getElem!_pos]
    have g3 : (w.val[3]!).val = w3.val := by rw [w3_post, getElem!_pos]
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, g0, g1, g2, g3,
      e2, e5, e10, e13, e18, e21, e26, e29, e31]
    omega

namespace Carry

theorem widen_spec (a : Array U32 9#usize) :
    ultrahonk_core.field.mont.widen a ⦃ w => ∀ j < 9, (w.val[j]!).val = limb a j ⦄ := by
  unfold ultrahonk_core.field.mont.widen
  step*
  intro j hj
  interval_cases j
  · show i1.val = limb a 0
    rw [i1_post, cast64_val, i_post, getElem_limb]
  · show i3.val = limb a 1
    rw [i3_post, cast64_val, i2_post, getElem_limb]
  · show i5.val = limb a 2
    rw [i5_post, cast64_val, i4_post, getElem_limb]
  · show i7.val = limb a 3
    rw [i7_post, cast64_val, i6_post, getElem_limb]
  · show i9.val = limb a 4
    rw [i9_post, cast64_val, i8_post, getElem_limb]
  · show i11.val = limb a 5
    rw [i11_post, cast64_val, i10_post, getElem_limb]
  · show i13.val = limb a 6
    rw [i13_post, cast64_val, i12_post, getElem_limb]
  · show i15.val = limb a 7
    rw [i15_post, cast64_val, i14_post, getElem_limb]
  · show i17.val = limb a 8
    rw [i17_post, cast64_val, i16_post, getElem_limb]

end Carry

open Carry

/-- The words of limbs below `2^29` holding a value below `2^256`. -/
theorem to_words_spec (a : Array U32 9#usize) (ha : Limbs29 a) (h256 : value a < 2^256) :
    ultrahonk_core.field.mont.to_words a ⦃ w => ∑ i ∈ Finset.range 4, (w.val[i]!).val * 2^(64*i) = value a ⦄ := by
  unfold ultrahonk_core.field.mont.to_words
  step with widen_spec a as ⟨w, hw⟩
  step*
  have l0 := ha 0 (by omega)
  have l1 := ha 1 (by omega)
  have l2 := ha 2 (by omega)
  have l3 := ha 3 (by omega)
  have l4 := ha 4 (by omega)
  have l5 := ha 5 (by omega)
  have l6 := ha 6 (by omega)
  have l7 := ha 7 (by omega)
  have l8 : limb a 8 < 2^24 := by have := limb8_le a; omega
  have g0 : a0.val = limb a 0 := by rw [a0_post, ← hw 0 (by omega), getElem!_pos]
  have g1 : a11.val = limb a 1 := by rw [a11_post, ← hw 1 (by omega), getElem!_pos]
  have g2 : a2.val = limb a 2 := by rw [a2_post, ← hw 2 (by omega), getElem!_pos]
  have g3 : a3.val = limb a 3 := by rw [a3_post, ← hw 3 (by omega), getElem!_pos]
  have g4 : a4.val = limb a 4 := by rw [a4_post, ← hw 4 (by omega), getElem!_pos]
  have g5 : a5.val = limb a 5 := by rw [a5_post, ← hw 5 (by omega), getElem!_pos]
  have g6 : a6.val = limb a 6 := by rw [a6_post, ← hw 6 (by omega), getElem!_pos]
  have g7 : a7.val = limb a 7 := by rw [a7_post, ← hw 7 (by omega), getElem!_pos]
  have g8 : a8.val = limb a 8 := by rw [a8_post, ← hw 8 (by omega), getElem!_pos]
  have e1 : i1.val = limb a 0 + limb a 1 * 2^29 := by
    rw [i1_post, UScalar.val_or, i_post, u64_size, g0, g1, or_shl _ _ 29 (by omega) (by omega)]
    omega
  have e3 : i3.val = limb a 0 + limb a 1 * 2^29 + (limb a 2 % 2^6) * 2^58 := by
    rw [i3_post, UScalar.val_or, i2_post, u64_size, e1, g2, or_shl _ _ 58 (by omega) (by omega)]
  have e6 : i6.val = limb a 2 / 2^6 + limb a 3 * 2^23 := by
    rw [i6_post, UScalar.val_or, i4_post, i5_post, u64_size, Nat.shiftRight_eq_div_pow, g2, g3,
      or_shl _ _ 23 (by omega) (by omega)]
    omega
  have e8 : i8.val = limb a 2 / 2^6 + limb a 3 * 2^23 + (limb a 4 % 2^12) * 2^52 := by
    rw [i8_post, UScalar.val_or, i7_post, u64_size, e6, g4, or_shl _ _ 52 (by omega) (by omega)]
  have e11 : i11.val = limb a 4 / 2^12 + limb a 5 * 2^17 := by
    rw [i11_post, UScalar.val_or, i9_post, i10_post, u64_size, Nat.shiftRight_eq_div_pow, g4,
      g5, or_shl _ _ 17 (by omega) (by omega)]
    omega
  have e13 : i13.val = limb a 4 / 2^12 + limb a 5 * 2^17 + (limb a 6 % 2^18) * 2^46 := by
    rw [i13_post, UScalar.val_or, i12_post, u64_size, e11, g6,
      or_shl _ _ 46 (by omega) (by omega)]
  have e16 : i16.val = limb a 6 / 2^18 + limb a 7 * 2^11 := by
    rw [i16_post, UScalar.val_or, i14_post, i15_post, u64_size, Nat.shiftRight_eq_div_pow, g6,
      g7, or_shl _ _ 11 (by omega) (by omega)]
    omega
  have e18 : i18.val = limb a 6 / 2^18 + limb a 7 * 2^11 + limb a 8 * 2^40 := by
    rw [i18_post, UScalar.val_or, i17_post, u64_size, e16, g8,
      or_shl _ _ 40 (by omega) (by omega)]
    omega
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have hl : ∀ j < 4, ((Array.make 4#usize [i3, i8, i13, i18]).val[j]!).val =
      [i3.val, i8.val, i13.val, i18.val][j]! := by
    intro j hj; interval_cases j <;> rfl
  rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega)]
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, e3, e8, e13, e18, value_eq]
  omega

namespace Carry

/-- Column `j` of a wide sum, as a number. -/
def col (s : Array U64 18#usize) (j : ℕ) : ℕ := (s.val[j]!).val
/-- Value of the first `n` columns; column `j` has weight `2^(29 j)`. -/
def wideN (s : Array U64 18#usize) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, col s j * 2^(29*j)
/-- The number that eighteen columns hold. -/
def wide (s : Array U64 18#usize) : ℕ := wideN s 18

theorem col_set_ne (a : Array U64 18#usize) (i : Usize) (x : U64) (j : ℕ) (h : j ≠ i.val) :
    col (a.set i x) j = col a j := by
  unfold col
  have := Array.getElem!_Nat_set_ne a i j x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  rw [this]

theorem col_set_eq (a : Array U64 18#usize) (i : Usize) (x : U64) (h : i.val < 18) :
    col (a.set i x) i.val = x.val := by
  unfold col; simp [h]

theorem wideN_succ (a : Array U64 18#usize) (n : ℕ) :
    wideN a (n+1) = wideN a n + col a n * 2^(29*n) := by
  simp [wideN, Finset.sum_range_succ]

theorem wideN_congr (a b : Array U64 18#usize) (n : ℕ) (h : ∀ j < n, col a j = col b j) :
    wideN a n = wideN b n := by
  unfold wideN
  exact Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]

theorem getElem_col (a : Array U64 18#usize) (i : ℕ) (h : i < a.val.length) :
    (a.val[i]).val = col a i := by
  unfold col; rw [getElem!_pos a.val i h]

theorem carry_loop_spec (s : Array U64 18#usize) (hs : ∀ j < 17, col s j < 2^64 - 2^35) :
    ultrahonk_core.field.mont.carry_loop s (Array.repeat 18#usize 0#u64) 0#u64 0#usize ⦃ o c =>
      (∀ j < 17, col o j < 2^29) ∧ c.val < 2^35 ∧
      wideN o 17 + c.val * 2^(29*17) = wideN s 17 ⦄ := by
  unfold ultrahonk_core.field.mont.carry_loop
  apply loop.spec_decr_nat (measure := fun x => 17 - x.2.2.val)
    (inv := fun (o, c, k) => k.val ≤ 17 ∧ c.val < 2^35 ∧ (∀ j < k.val, col o j < 2^29) ∧
      wideN o k.val + c.val * 2^(29*k.val) = wideN s k.val)
  · rintro ⟨o, c, k⟩ ⟨hk, hc, ho, hv⟩
    unfold ultrahonk_core.field.mont.carry_loop.body ultrahonk_core.field.mont.N ultrahonk_core.field.mont.W
    step*
    · have hk17 : k.val < 17 := by scalar_tac
      have hsl := hs k.val hk17
      have e2 : i2.val = col s k := by rw [i2_post, getElem_col]
      have et : t.val = col s k + c.val := by
        rw [t_post, core.num.U64.wrapping_add_val_eq, e2, size64]; omega
      have e4 : i4.val = t.val % 2^29 := by
        rw [i4_post, UScalar.val_and, i3_post, Nat.and_two_pow_sub_one_eq_mod]
      have ec : c1.val = t.val / 2^29 := by rw [c1_post, Nat.shiftRight_eq_div_pow]
      rw [k1_post, a_post]
      refine ⟨by omega, by omega, ?_, ?_, by omega⟩
      · intro j hj
        by_cases e : j = k.val
        · subst e; rw [col_set_eq _ _ _ (by omega)]; omega
        · rw [col_set_ne _ _ _ _ e]; exact ho j (by omega)
      · rw [wideN_succ, wideN_succ, wideN_congr (o.set k i4) o k.val
          (fun j hj => col_set_ne _ _ _ _ (by omega)), col_set_eq _ _ _ (by omega)]
        have h3 : 2^(29*(k.val+1)) = 2^29 * 2^(29*k.val) := by ring
        have hd : i4.val + 2^29 * c1.val = col s k + c.val := by omega
        rw [h3]
        linear_combination hv + 2^(29*k.val) * hd
    all_goals
      have : k.val = 17 := by scalar_tac
      rw [this] at ho hv
      exact ⟨ho, hc, hv⟩
  · show 0 ≤ 17 ∧ _
    have e0 : (0#usize).val = 0 := rfl
    have e1 : (0#u64).val = 0 := rfl
    simp only [e0, e1, wideN, Finset.range_zero, Finset.sum_empty]
    simp

end Carry

open Carry

/-- Carries columns 0 to 16 into the next one. -/
theorem carry_spec (s : Array U64 18#usize) (hs : ∀ j < 17, col s j < 2^64 - 2^35)
    (hv : wide s < 2^557) :
    ultrahonk_core.field.mont.carry s ⦃ o => (∀ j < 17, col o j < 2^29) ∧ wide o = wide s ⦄ := by
  unfold ultrahonk_core.field.mont.carry ultrahonk_core.field.mont.N
  step with carry_loop_spec s hs as ⟨o1, c, ho, hc, hw⟩
  step*
  have e17 : i1.val = 17 := by scalar_tac
  have e4 : i4.val = 17 := by scalar_tac
  have hs17 : wide s = wideN s 17 + col s 17 * 2^493 := by rw [wide, wideN_succ]
  have e2 : i2.val = col s 17 := by rw [i2_post, getElem_col, e17]
  have hsum : (c.val + col s 17) * 2^493 < 2^557 := by
    have : wideN o1 17 + (c.val + col s 17) * 2^493 = wide s := by
      rw [hs17, ← hw]; ring
    omega
  have hlt : c.val + col s 17 < 2^64 := by
    by_contra h
    have : 2^64 * 2^493 ≤ (c.val + col s 17) * 2^493 := Nat.mul_le_mul_right _ (by omega)
    omega
  have e3 : i3.val = col s 17 + c.val := by
    rw [i3_post, core.num.U64.wrapping_add_val_eq, e2, size64]; omega
  rw [o_post]
  refine ⟨fun j hj => by rw [col_set_ne _ _ _ _ (by omega)]; exact ho j hj, ?_⟩
  rw [wide, wideN_succ, wideN_congr (o1.set i4 i3) o1 17
    (fun j hj => col_set_ne _ _ _ _ (by omega)), ← e4, col_set_eq _ _ _ (by omega), e3, e4,
    hs17, ← hw]
  ring
