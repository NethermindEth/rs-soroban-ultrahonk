module
public import FieldProof.Words
/-! `fr_add.add` of `src/fr_add.rs` returns `(a + b) mod r` for `a` and `b` below `r`. -/
@[expose] public section
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Add

theorem adc_spec (a b : Array U64 4#usize) :
    fr_add.adc a b ⦃ s => wN s 4 = (wN a 4 + wN b 4) % 2^256 ⦄ := by
  unfold fr_add.adc fr_add.adc_loop
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.2.val)
    (inv := fun (s, c, i) => i.val ≤ 4 ∧ c.val ≤ 1 ∧
      wN s i.val + c.val * 2^(64*i.val) = wN a i.val + wN b i.val)
  · rintro ⟨s, c, i⟩ ⟨hi, hc, hv⟩
    unfold fr_add.adc_loop.body
    step*
    · have hi4 : i.val < 4 := by scalar_tac
      have ha := W_lt a i
      have hb := W_lt b i
      have et : t.val = W a i + W b i + c.val := by
        simp [*, UScalar.cast_val_eq, W_get]; omega
      have e6 : i6.val = t.val % 2^64 := by simp [*, UScalar.cast_val_eq]
      have ec : carry1.val = t.val / 2^64 := by simp [*, Nat.shiftRight_eq_div_pow]
      rw [i7_post, a1_post]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [wN_succ, wN_succ, wN_succ, wN_set, W_set_eq _ _ _ (by scalar_tac)]
      have h3 : 2^(64*(i.val+1)) = 2^64 * 2^(64*i.val) := by ring
      have hd : i6.val + 2^64 * carry1.val = W a i + W b i + c.val := by omega
      rw [h3]
      linear_combination hv + 2^(64*i.val) * hd
    · have : i.val = 4 := by scalar_tac
      rw [this] at hv
      have := wN_lt s
      omega
  · simp [wN]

theorem sbb_spec (a b : Array U64 4#usize) :
    fr_add.sbb a b ⦃ d c => c.val ≤ 1 ∧ wN d 4 + wN b 4 = wN a 4 + c.val * 2^256 ⦄ := by
  unfold fr_add.sbb fr_add.sbb_loop
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.2.val)
    (inv := fun (d, c, i) => i.val ≤ 4 ∧ c.val ≤ 1 ∧
      wN d i.val + wN b i.val = wN a i.val + c.val * 2^(64*i.val))
  · rintro ⟨d, c, i⟩ ⟨hi, hc, hv⟩
    unfold fr_add.sbb_loop.body
    dsimp only
    split
    · have hi4 : i.val < 4 := by scalar_tac
      step as ⟨i1, i1_post1⟩
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post1⟩
      step as ⟨i4, i4_post⟩
      step as ⟨i5, i5_post⟩
      step as ⟨t, t_post⟩
      step as ⟨i6, i6_post⟩
      step as ⟨a1, a1_post⟩
      step as ⟨borrow1, borrow1_post⟩
      step as ⟨i7, i7_post⟩
      have ha := W_lt a i
      have hb := W_lt b i
      have e2 : i2.val = W a i := by simp [i2_post, i1_post1, W_get]
      have e5 : i5.val = W b i + c.val := by simp [i5_post, i4_post, i3_post1, W_get]
      have et : t.val = (W a i + (2^128 - (W b i + c.val))) % 2^128 := by
        rw [t_post, core.num.U128.wrapping_sub, UScalar.wrapping_sub_val_eq, e2, e5]
        simp [U128.size, U128.numBits]
      have e6 : i6.val = t.val % 2^64 := by simp [i6_post]
      have ec : borrow1.val = t.val / 2^127 := by simp [borrow1_post, Nat.shiftRight_eq_div_pow]
      rw [i7_post, a1_post]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [wN_succ, wN_succ, wN_succ, wN_set, W_set_eq _ _ _ (by scalar_tac)]
      have h3 : 2^(64*(i.val+1)) = 2^64 * 2^(64*i.val) := by ring
      have hd : i6.val + W b i + c.val = W a i + 2^64 * borrow1.val := by omega
      rw [h3]
      linear_combination hv + 2^(64*i.val) * hd
    · have : i.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      rw [this] at hv
      exact ⟨hc, hv⟩
  · simp [wN]

theorem R_lt : wN fr_add.R 4 < 2^254 := by
  rw [wN_four]; simp [W, fr_add.R]

end Add

/-- For `a` and `b` below `r`, `fr_add.add a b` returns `(a + b) mod r`. -/
theorem add_spec (a b : Array U64 4#usize) (ha : wN a 4 < wN fr_add.R 4)
    (hb : wN b 4 < wN fr_add.R 4) :
    fr_add.add a b ⦃ c => wN c 4 = (wN a 4 + wN b 4) % wN fr_add.R 4 ⦄ := by
  unfold fr_add.add
  have := Add.R_lt
  step with Add.adc_spec a b as ⟨s, hs⟩
  rw [Nat.mod_eq_of_lt (by omega)] at hs
  step with Add.sbb_spec s fr_add.R as ⟨d, c, hc, hd⟩
  have := wN_lt d
  split
  · rename_i h
    have h0 : c.val = 0 := by simp [h]
    simp only [WP.spec_ok]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i h
    have h1 : c.val = 1 := by have : c.val ≠ 0 := fun e => h (by scalar_tac); omega
    simp only [WP.spec_ok]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
