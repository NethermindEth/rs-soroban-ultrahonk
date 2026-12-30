import FieldProof.LibraryMul
/-! crypto-bigint remainders `const_rem` and `const_rem_wide` for any modulus that is not zero. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Library

theorem words_of_u256 (a : U4) :
    u256 a = W a.limbs 0 + W a.limbs 1 * 2^64 + W a.limbs 2 * 2^128 + W a.limbs 3 * 2^192 := by
  rw [u256_eq, wN_four]

/-- `a ||| b` adds when `a` is below `2^255` and `b` is a multiple of `2^255`. -/
theorem bitor_top (a b z : U4) (ha : u256 a < 2^255) (e : ℕ)
    (hb : u256 b = 2^255 * e) (hz : ∀ k < 4, W z.limbs k = W a.limbs k ||| W b.limbs k) :
    u256 z = u256 a + u256 b := by
  have A0 := W_lt a.limbs 0
  have A1 := W_lt a.limbs 1
  have A2 := W_lt a.limbs 2
  have A3 := W_lt a.limbs 3
  have B0 := W_lt b.limbs 0
  have B1 := W_lt b.limbs 1
  have B2 := W_lt b.limbs 2
  have B3 := W_lt b.limbs 3
  rw [words_of_u256] at ha hb
  have b0 : W b.limbs 0 = 0 := by omega
  have b1 : W b.limbs 1 = 0 := by omega
  have b2 : W b.limbs 2 = 0 := by omega
  have b3 : W b.limbs 3 = 2^63 * e := by omega
  have a3 : W a.limbs 3 < 2^63 := by omega
  rw [words_of_u256, words_of_u256, words_of_u256, hz 0 (by omega), hz 1 (by omega),
    hz 2 (by omega), hz 3 (by omega), b0, b1, b2, b3, Nat.or_zero, Nat.or_zero, Nat.or_zero,
    Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt a3]
  ring

/-- `a ||| b` is `b` when `a` is zero. -/
theorem bitor_zero (a b z : U4) (ha : u256 a = 0)
    (hz : ∀ k < 4, W z.limbs k = W a.limbs k ||| W b.limbs k) : u256 z = u256 b := by
  rw [words_of_u256] at ha
  have a0 : W a.limbs 0 = 0 := by omega
  have a1 : W a.limbs 1 = 0 := by omega
  have a2 : W a.limbs 2 = 0 := by omega
  have a3 : W a.limbs 3 = 0 := by omega
  rw [words_of_u256, words_of_u256, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega),
    hz 3 (by omega), a0, a1, a2, a3]
  simp

theorem spec_eq {α} {m : Result α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m <;> simp_all

theorem BITS_eq : crypto_bigint.uint.Uint.BITS 4#usize = ok 256#usize := by
  apply spec_eq
  unfold crypto_bigint.uint.Uint.BITS crypto_bigint.limb.Limb.BITS
  step*

/-- Value of a pair `(lower, upper)`. -/
def V (p : U4 × U4) : ℕ := u256 p.1 + 2^256 * u256 p.2

theorem shr_wide_one_spec (p : U4 × U4) :
    crypto_bigint.uint.shr.Uint.shr_vartime_wide p 1#usize ⦃ q => V q = V p / 2 ⦄ := by
  obtain ⟨lo, hi⟩ := p
  unfold crypto_bigint.uint.shr.Uint.shr_vartime_wide
  simp only [BITS_eq]
  step with shr_one_spec as ⟨nu, hnu⟩
  step with shr_one_spec as ⟨nl, hnl⟩
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨k, hk⟩
  have hk : k.val = 255 := by scalar_tac
  step with shl_vartime_spec as ⟨u, hu⟩
  step as ⟨z, hz⟩
  have hl := u256_lt lo
  have hh := u256_lt hi
  have hu' : u256 u = 2^255 * (u256 hi % 2) := by
    rw [hu, hk]
    have : (2:ℕ)^256 = 2^255 * 2 := by norm_num
    rw [this, Nat.mul_comm (u256 hi), Nat.mul_mod_mul_left]
  have := bitor_top nl u z (by omega) (u256 hi % 2) hu' hz
  simp only [V]
  rw [this, hu', hnl, hnu]
  omega

theorem shl_wide_spec (m z : U4) (hz : u256 z = 0) (n : Usize) (hn : 256 ≤ n.val)
    (hm : u256 m * 2^(n.val - 256) < 2^256) :
    crypto_bigint.uint.shl.Uint.shl_vartime_wide (m, z) n ⦃ q => V q = u256 m * 2^n.val ⦄ := by
  unfold crypto_bigint.uint.shl.Uint.shl_vartime_wide
  simp only [BITS_eq]
  step with shl_vartime_spec as ⟨nl, hnl⟩
  step with shl_vartime_spec as ⟨nu, hnu⟩
  rw [ite_eq_left (by scalar_tac)]
  step as ⟨k, hk⟩
  have hk : k.val = n.val - 256 := by scalar_tac
  step with shl_vartime_spec as ⟨u, hu⟩
  step as ⟨w, hw⟩
  have e : 2^n.val = 2^256 * 2^(n.val - 256) := by rw [← pow_add, Nat.add_sub_cancel' hn]
  have h1 : u256 nl = 0 := by rw [hnl, e, Nat.mul_left_comm, Nat.mul_mod_right]
  have h2 : u256 nu = 0 := by rw [hnu, hz]; simp
  have h3 := bitor_zero nu u w h2 hw
  simp only [V]
  rw [h1, h3, hu, hk, Nat.mod_eq_of_lt hm, e]
  ring

theorem const_rem_loop_spec (m x : ℕ) (hm : 0 < m) (bd : Usize) (rem c : U4)
    (hc : u256 c = m * 2^bd.val) (hr : u256 rem < 2 * u256 c) (hx : u256 rem % m = x % m) :
    crypto_bigint.uint.div.Uint.const_rem_loop bd rem c ⦃ z => u256 z = x % m ⦄ := by
  unfold crypto_bigint.uint.div.Uint.const_rem_loop
  apply loop.spec_decr_nat (measure := fun s => s.1.val)
    (inv := fun (bd, rem, c) => u256 c = m * 2^bd.val ∧ u256 rem < 2 * u256 c ∧
      u256 rem % m = x % m)
  · rintro ⟨bd, rem, c⟩ ⟨hc, hr, hx⟩
    unfold crypto_bigint.uint.div.Uint.const_rem_loop.body crypto_bigint.limb.Limb.ZERO
    dsimp only
    step with sbb_spec rem c 0#u64 mask_zero as ⟨d, b, hb, hd⟩
    step with from_mask_spec b hb as ⟨cc, hcc⟩
    subst hcc
    step with ct_select_spec as ⟨r1, hr1⟩
    rw [bit_zero] at hd
    have hdl := u256_lt d
    have hrl := u256_lt rem
    generalize (2:ℕ)^256 = P at hd hdl hrl
    have key : u256 r1 < u256 c ∧ u256 r1 % m = x % m := by
      rcases bit_cases hb with ⟨_, h'⟩ | ⟨_, h'⟩
      · rw [h'] at hd; rw [hr1, ite_eq_left h']
        have e : u256 d + u256 c = u256 rem := by simpa using hd
        refine ⟨by omega, ?_⟩
        rw [← hx, ← e, hc, Nat.add_mul_mod_self_left]
      · rw [h'] at hd; rw [hr1, ite_eq_right (by omega)]
        exact ⟨by omega, hx⟩
    split
    · rename_i h0
      have h0 : bd.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [hc, h0, pow_zero, Nat.mul_one] at key
      rw [← key.2, Nat.mod_eq_of_lt key.1]
    · rename_i h0
      have h0 : bd.val ≠ 0 := by scalar_tac
      step as ⟨bd1, hbd1⟩
      step with shr_one_spec as ⟨c1, hc1⟩
      have e : 2^bd.val = 2 * 2^bd1.val := by
        rw [← pow_succ', show bd1.val + 1 = bd.val by omega]
      have hc1' : u256 c1 = m * 2^bd1.val := by
        rw [hc1, hc, e, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]
      have k1 := key.1
      rw [hc, e] at k1
      refine ⟨hc1', ?_, key.2, by omega⟩
      rw [hc1']; linarith
  · exact ⟨hc, hr, hx⟩

theorem const_rem_spec (x m : U4) (hm : u256 m ≠ 0) :
    crypto_bigint.uint.div.Uint.const_rem x m ⦃ q => u256 q.1 = u256 x % u256 m ⦄ := by
  unfold crypto_bigint.uint.div.Uint.const_rem
  step with bits_vartime_spec m hm as ⟨mb, h1, h2, h3, h4⟩
  simp only [BITS_eq]
  step as ⟨bd, hbd⟩
  step with shl_vartime_spec as ⟨c, hc⟩
  have e : 2^256 = 2^mb.val * 2^bd.val := by rw [← pow_add, show mb.val + bd.val = 256 by omega]
  have hc' : u256 c = u256 m * 2^bd.val := by
    rw [hc, Nat.mod_eq_of_lt]
    rw [e]; exact Nat.mul_lt_mul_of_pos_right h4 (by positivity)
  have e2 : 2^256 = 2 * (2^(mb.val - 1) * 2^bd.val) := by
    rw [← pow_add, ← pow_succ', show mb.val - 1 + bd.val + 1 = 256 by omega]
  have hx := u256_lt x
  have hlow : 2^256 ≤ 2 * u256 c := by
    rw [hc', e2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
  apply WP.spec_bind (const_rem_loop_spec (u256 m) (u256 x) (by omega) bd x c hc' (by omega) rfl)
  intro z hz
  step*

theorem V_lt (p : U4 × U4) : V p < 2^512 := by
  have := u256_lt p.1; have := u256_lt p.2; unfold V; omega

theorem const_rem_wide_loop_spec (m X : ℕ) (hm : 0 < m) (hm2 : m < 2^256) (bd : Usize) (lo hi : U4) (c : U4 × U4)
    (hc : V c = m * 2^bd.val) (hr : V (lo, hi) < 2 * V c) (hx : V (lo, hi) % m = X % m) :
    crypto_bigint.uint.div.Uint.const_rem_wide_loop bd lo hi c ⦃ z => u256 z = X % m ⦄ := by
  unfold crypto_bigint.uint.div.Uint.const_rem_wide_loop
  apply loop.spec_decr_nat (measure := fun s => s.1.val)
    (inv := fun (bd, lo, hi, c) => V c = m * 2^bd.val ∧ V (lo, hi) < 2 * V c ∧
      V (lo, hi) % m = X % m)
  · rintro ⟨bd, lo, hi, ⟨u, u1⟩⟩ ⟨hc, hr, hx⟩
    unfold crypto_bigint.uint.div.Uint.const_rem_wide_loop.body crypto_bigint.limb.Limb.ZERO
    dsimp only
    step with sbb_spec lo u 0#u64 mask_zero as ⟨ls, b, hb, hls⟩
    step with sbb_spec hi u1 b hb as ⟨us, b1, hb1, hus⟩
    step with from_mask_spec b1 hb1 as ⟨cc, hcc⟩
    subst hcc
    step with ct_select_spec as ⟨l1, hl1⟩
    step with ct_select_spec as ⟨h1, hh1⟩
    rw [bit_zero] at hls
    have A1 := u256_lt ls
    have A2 := u256_lt us
    have A3 := u256_lt lo
    have A4 := u256_lt hi
    have A5 := u256_lt u
    have A6 := u256_lt u1
    have hb' : bit b ≤ 1 := by rcases bit_cases hb with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
    simp only [V] at hc hr hx
    have key : V (l1, h1) < V (u, u1) ∧ V (l1, h1) % m = X % m := by
      simp only [V]
      rcases bit_cases hb1 with ⟨_, e⟩ | ⟨_, e⟩
      · rw [hl1, hh1, ite_eq_left e, ite_eq_left e]
        rw [e] at hus
        have E : u256 ls + 2^256 * u256 us + (u256 u + 2^256 * u256 u1)
            = u256 lo + 2^256 * u256 hi := by omega
        refine ⟨by omega, ?_⟩
        rw [← hx, ← E, hc, Nat.add_mul_mod_self_left]
      · rw [hl1, hh1, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [e] at hus
        exact ⟨by omega, hx⟩
    split
    · rename_i h0
      have h0 : bd.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      simp only [V] at key
      rw [hc, h0, pow_zero, Nat.mul_one] at key
      have : u256 h1 = 0 := by omega
      rw [← key.2, this, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    · rename_i h0
      have h0 : bd.val ≠ 0 := by scalar_tac
      step as ⟨bd1, hbd1⟩
      step with shr_wide_one_spec as ⟨c1, hc1⟩
      have e : 2^bd.val = 2 * 2^bd1.val := by
        rw [← pow_succ', show bd1.val + 1 = bd.val by omega]
      have hc' : V (u, u1) = m * 2^bd.val := by simp only [V]; exact hc
      have hc1' : V c1 = m * 2^bd1.val := by
        rw [hc1, hc', e, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by norm_num)]
      have k1 := key.1
      rw [hc', e] at k1
      refine ⟨hc1', ?_, key.2, by omega⟩
      rw [hc1']; linarith
  · exact ⟨hc, hr, hx⟩

theorem const_rem_wide_spec (lo hi m : U4) (hm : u256 m ≠ 0) :
    crypto_bigint.uint.div.Uint.const_rem_wide (lo, hi) m ⦃ q =>
      u256 q.1 = (u256 lo + 2^256 * u256 hi) % u256 m ⦄ := by
  unfold crypto_bigint.uint.div.Uint.const_rem_wide
  step with bits_vartime_spec m hm as ⟨mb, h1, h2, h3, h4⟩
  simp only [BITS_eq]
  step as ⟨i1, hi1⟩
  step as ⟨bd, hbd⟩
  have hbd' : bd.val = 512 - mb.val := by rw [hbd, hi1]
  step with uint_zero_spec as ⟨z, hz⟩
  have hm' : u256 m * 2^(bd.val - 256) < 2^256 := by
    have e : 2^256 = 2^mb.val * 2^(bd.val - 256) := by
      rw [← pow_add, show mb.val + (bd.val - 256) = 256 by omega]
    rw [e]; exact Nat.mul_lt_mul_of_pos_right h4 (by positivity)
  apply WP.spec_bind (shl_wide_spec m z (u256_of_zero z hz) bd (by omega) hm')
  intro c hc
  have e2 : 2^512 = 2 * (2^(mb.val - 1) * 2^bd.val) := by
    rw [← pow_add, ← pow_succ', show mb.val - 1 + bd.val + 1 = 512 by omega]
  have hlow : 2^512 ≤ 2 * V c := by
    rw [hc, e2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
  have := V_lt (lo, hi)
  apply WP.spec_bind (const_rem_wide_loop_spec (u256 m) (u256 lo + 2^256 * u256 hi) (by omega)
    (u256_lt m) bd lo hi c hc (by omega) rfl)
  intro r hr
  step*

end Library
