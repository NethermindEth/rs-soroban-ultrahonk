import FieldProof.LibraryBits
/-! crypto-bigint shifts and bit length on four words. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Library

theorem from_lsb_spec (v : U64) (h : v.val ≤ 1) :
    crypto_bigint.ct_choice.CtChoice.from_lsb v ⦃ c => Mask c ∧ bit c = v.val ⦄ := by
  unfold crypto_bigint.ct_choice.CtChoice.from_lsb core.num.U64.wrapping_neg
  have hv : v = 0#u64 ∨ v = 1#u64 := by
    rcases (by omega : v.val = 0 ∨ v.val = 1) with h | h
    · exact Or.inl (UScalar.eq_of_val_eq h)
    · exact Or.inr (UScalar.eq_of_val_eq h)
  rcases hv with rfl | rfl
  · simp [massert, Mask, bit, U64.size, U64.numBits]
  · simp [massert, Mask, bit, U64.size, U64.numBits]

@[step] theorem ct_is_nonzero_spec (a : U64) :
    crypto_bigint.limb.cmp.Limb.ct_is_nonzero a ⦃ c => Mask c ∧ bit c = if a.val = 0 then 0 else 1 ⦄ := by
  unfold crypto_bigint.limb.cmp.Limb.ct_is_nonzero crypto_bigint.limb.HI_BIT
    crypto_bigint.limb.Limb.BITS core.num.U64.wrapping_neg
  step as ⟨o, ho⟩
  step as ⟨s, hs⟩
  step as ⟨t, ht⟩
  have ha := U64_lt a
  have hn : (core.num.U64.wrapping_sub 0#u64 a).val = (2^64 - a.val) % 2^64 := by
    rw [core.num.U64.wrapping_sub_val_eq]; simp [U64.size, U64.numBits]
  have et : t.val = if a.val = 0 then 0 else 1 := by
    rw [ht, hs, Nat.shiftRight_eq_div_pow, ho, UScalar.val_or, hn]
    split
    · rename_i h; simp [h]
    · rename_i h
      have h1 := Nat.left_le_or (n := a.val) (m := (2^64 - a.val) % 2^64)
      have h2 := Nat.right_le_or (n := a.val) (m := (2^64 - a.val) % 2^64)
      have h3 := Nat.or_lt_two_pow ha (show (2^64 - a.val) % 2^64 < 2^64 by omega)
      omega
  apply WP.spec_mono (from_lsb_spec t (by rw [et]; split <;> omega))
  intro c ⟨h1, h2⟩
  exact ⟨h1, by rw [h2, et]⟩

@[step] theorem if_true_spec (c x : U64) :
    crypto_bigint.ct_choice.CtChoice.if_true c x ⦃ y => y.val = x.val &&& c.val ⦄ := by
  unfold crypto_bigint.ct_choice.CtChoice.if_true
  simp

/-- `x * 2^n` and `y / 2^(64-n)` fill the two parts of one word. -/
theorem join (x y n : ℕ) (hy : y < 2^64) (hn : n < 64) :
    x * 2^n % 2^64 ||| y / 2^(64-n) = 2^n * (x % 2^(64-n)) + y / 2^(64-n) := by
  have e : 2^64 = 2^n * 2^(64-n) := by rw [← pow_add]; congr 1; omega
  rw [Nat.mul_comm x, e, Nat.mul_mod_mul_left]
  rw [Nat.two_pow_add_eq_or_of_lt]
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← e]; exact hy

theorem shl_words (x0 x1 x2 x3 n : ℕ) (hn : n < 64) :
    2^n * (x0 % 2^(64-n)) + (2^n * (x1 % 2^(64-n)) + x0 / 2^(64-n)) * 2^64
      + (2^n * (x2 % 2^(64-n)) + x1 / 2^(64-n)) * 2^128
      + (2^n * (x3 % 2^(64-n)) + x2 / 2^(64-n)) * 2^192 + 2^256 * (x3 / 2^(64-n))
    = (x0 + x1 * 2^64 + x2 * 2^128 + x3 * 2^192) * 2^n := by
  have e : 2^64 = 2^n * 2^(64-n) := by rw [← pow_add]; congr 1; omega
  have d := fun x => Nat.div_add_mod x (2^(64-n))
  have d' : ∀ x, 2^n * (x % 2^(64-n)) + 2^64 * (x / 2^(64-n)) = x * 2^n := by
    intro x; rw [e]; linear_combination 2^n * d x
  linear_combination d' x0 + 2^64 * d' x1 + 2^128 * d' x2 + 2^192 * d' x3

@[step] theorem shl_limb_spec (x : crypto_bigint.uint.Uint 4#usize) (n : Usize) (hn : n.val < 64) :
    crypto_bigint.uint.shl.Uint.shl_limb x n ⦃ z _ => u256 z = u256 x * 2^n.val % 2^256 ⦄ := by
  unfold crypto_bigint.uint.shl.Uint.shl_limb crypto_bigint.limb.Limb.BITS
    crypto_bigint.uint.shl.Uint.shl_limb_loop crypto_bigint.uint.Uint.new
    crypto_bigint.limb.Limb.ZERO
  dsimp only
  step as ⟨n1, hn1⟩
  have hn1 : n1.val = n.val := by rw [hn1, UScalar.cast_val_eq]; simp; omega
  step as ⟨nz, hz, hnz⟩
  step as ⟨ls, hls⟩
  have hls : ls.val = n.val := by rw [hls, UScalar.cast_val_eq]; simp; omega
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2 : i2.val = 64 - n.val := by rw [hi2, UScalar.cast_val_eq]; simp; omega
  step as ⟨rs, hrs⟩
  have hrs : rs.val = if n.val = 0 then 0 else 64 - n.val := by
    rw [hrs, hnz, hn1]; split <;> simp [*]
  step as ⟨i3, hi3⟩
  step as ⟨l1, hl1⟩
  step as ⟨i4, hi4⟩
  have hi4 : i4.val = n.val := by rw [hi4, UScalar.cast_val_eq]; simp; omega
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨carry, hcarry⟩
  apply WP.spec_bind (Pₘ := fun l => ∀ k < 4, 0 < k →
    W l k = 2^n.val * (W x.limbs k % 2^(64-n.val)) + W x.limbs (k-1) / 2^(64-n.val))
  · apply loop.spec_decr_nat (measure := fun x => x.2.val)
      (inv := fun (l, i) => i.val < 4 ∧ ∀ k < 4, i.val < k →
        W l k = 2^n.val * (W x.limbs k % 2^(64-n.val)) + W x.limbs (k-1) / 2^(64-n.val))
    · rintro ⟨l, i⟩ ⟨hi, hl⟩
      unfold crypto_bigint.uint.shl.Uint.shl_limb_loop.body
      dsimp only
      split
      · have hi0 : 0 < i.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step as ⟨j, hj⟩
        step as ⟨c, hc⟩
        step as ⟨d, hd⟩
        · rw [hrs]; split <;> scalar_tac
        step as ⟨g, hg⟩
        step as ⟨v, hv⟩
        step as ⟨l', hl'⟩
        have ea : a.val = W x.limbs i := by rw [ha, W_get]
        have ec : c.val = W x.limbs (i.val - 1) := by rw [hc, W_get, hj]
        have eb : b.val = W x.limbs i * 2^n.val % 2^64 := by
          rw [hb, hls, Nat.shiftLeft_eq, ea]; simp [U64.size, U64.numBits]
        have eg : g.val = W x.limbs (i.val-1) / 2^(64-n.val) := by
          rw [hg, hd, Nat.shiftRight_eq_div_pow, ec, hrs]
          rcases bit_cases hz with ⟨h, h'⟩ | ⟨h, h'⟩
          · rw [hnz, hn1] at h'
            have h0 : n.val = 0 := by by_contra h0; simp [h0] at h'
            rw [h, h0, Nat.and_zero, Nat.div_eq_of_lt (W_lt _ _)]
          · rw [hnz, hn1] at h'
            have h0 : ¬ n.val = 0 := by intro h0; simp [h0] at h'
            rw [h, ite_eq_right h0, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
            exact lt_of_le_of_lt (Nat.div_le_self _ _) (W_lt _ _)
        rw [hl']
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro k hk hk'
        by_cases e : k = i.val
        · subst e
          rw [W_set_eq _ _ _ (by simpa using hi), hv, UScalar.val_or, eb, eg]
          exact join _ _ _ (W_lt _ _) hn
        · rw [W_set_ne _ _ _ _ e]
          exact hl k hk (by scalar_tac)
      · have : i.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this] at hl
    · refine ⟨by scalar_tac, ?_⟩
      intro k hk hk'; scalar_tac
  · intro l hl
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨l', hl'⟩
    have ea : a.val = W x.limbs 0 := by rw [ha]; exact W_get _ _ _
    have eb : W l' 0 = 2^n.val * (W x.limbs 0 % 2^(64-n.val)) := by
      have := W_set_eq l 0#usize b (by simp)
      rw [hl']
      refine this.trans ?_
      have h := join (W x.limbs 0) 0 n.val (by norm_num) hn
      rw [Nat.zero_div, Nat.or_zero, Nat.add_zero] at h
      rw [hb, hls, Nat.shiftLeft_eq, ea, ← h]; simp [U64.size, U64.numBits]
    have e : ∀ k < 4, 0 < k → W l' k = W l k := fun k hk h0 => by
      rw [hl', W_set_ne _ _ _ _ (by simp; omega)]
    have S := shl_words (W x.limbs 0) (W x.limbs 1) (W x.limbs 2) (W x.limbs 3) n.val hn
    have B := wN_lt l' 4
    rw [u256_eq, u256_eq, wN_four x.limbs, ← S]
    simp only at *
    rw [wN_four] at B ⊢
    rw [e 1 (by omega) (by omega), e 2 (by omega) (by omega), e 3 (by omega) (by omega),
      hl 1 (by omega) (by omega), hl 2 (by omega) (by omega), hl 3 (by omega) (by omega), eb] at B ⊢
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt B]

@[step] theorem shl_vartime_spec (x : crypto_bigint.uint.Uint 4#usize) (n : Usize) :
    crypto_bigint.uint.shl.Uint.shl_vartime x n ⦃ z => u256 z = u256 x * 2^n.val % 2^256 ⦄ := by
  unfold crypto_bigint.uint.shl.Uint.shl_vartime crypto_bigint.limb.Limb.BITS
    crypto_bigint.uint.shl.Uint.shl_vartime_loop crypto_bigint.limb.Limb.ZERO
  dsimp only
  step as ⟨i, hi⟩
  split
  · have h : 256 ≤ n.val := by scalar_tac
    have e : 2^n.val = 2^256 * 2^(n.val-256) := by rw [← pow_add, Nat.add_sub_cancel' h]
    simp only [WP.spec_ok]
    rw [e, Nat.mul_left_comm, Nat.mul_mod_right]
    refine u256_of_zero _ fun k hk => ?_
    rw [W_repeat _ _ (by simpa using hk)]; simp
  · have h : n.val < 256 := by scalar_tac
    step as ⟨s, hs⟩
    step as ⟨q, hq⟩
    have hs : s.val = n.val / 64 := by rw [hs]
    have hq : q.val = n.val % 64 := by rw [hq]
    have hs4 : s.val < 4 := by omega
    apply WP.spec_bind (Pₘ := fun l => ∀ k < 4, W l k = if k < s.val then 0 else W x.limbs (k - s.val))
    · apply loop.spec_decr_nat (measure := fun x => x.2.val)
        (inv := fun (l, i) => s.val ≤ i.val ∧ i.val ≤ 4 ∧ (∀ k < i.val, W l k = 0) ∧
          ∀ k < 4, i.val ≤ k → W l k = W x.limbs (k - s.val))
      · rintro ⟨l, i⟩ ⟨h1, h2, h3, h4⟩
        unfold crypto_bigint.uint.shl.Uint.shl_vartime_loop.body
        dsimp only
        split
        · step as ⟨j, hj⟩
          step as ⟨j2, hj2⟩
          step as ⟨a, ha⟩
          step as ⟨l', hl'⟩
          have e : j.val = i.val - 1 := by scalar_tac
          have e1 : s.val < i.val := by scalar_tac
          have ea : a.val = W x.limbs (j.val - s.val) := by rw [ha, W_get, hj2]
          rw [hl']
          refine ⟨by omega, by omega, ?_, ?_, by omega⟩
          · intro k hk
            rw [W_set_ne _ _ _ _ (by omega)]; exact h3 k (by omega)
          · intro k hk hk'
            by_cases e : k = j.val
            · subst e
              rw [W_set_eq _ _ _ (by simpa using hk), ea]
            · rw [W_set_ne _ _ _ _ e]; exact h4 k hk (by omega)
        · have e : i.val = s.val := by scalar_tac
          simp only [WP.spec_ok]
          intro k hk
          split
          · exact h3 k (by omega)
          · exact h4 k hk (by omega)
      · refine ⟨by scalar_tac, by simp, ?_, ?_⟩
        · intro k hk; rw [W_repeat _ _ hk]; simp
        · intro k hk hk'; simp at hk'; omega
    · intro l hl
      step with shl_limb_spec as ⟨z, w, hz⟩
      rw [hz, hq]
      have e : u256 ({ limbs := l } : crypto_bigint.uint.Uint 4#usize)
          = u256 x * 2^(64*s.val) % 2^256 := by
        have B0 := W_lt x.limbs 0
        have B1 := W_lt x.limbs 1
        have B2 := W_lt x.limbs 2
        have B3 := W_lt x.limbs 3
        rw [u256_eq, u256_eq, wN_four, wN_four]
        simp only
        rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega)]
        have : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> simp <;> omega
      rw [e, Nat.mod_mul_mod, Nat.mul_assoc, ← pow_add]
      congr 3; omega

/-- Shift by one bit, the only right shift that the remainder loops use. -/
@[step] theorem shr_one_spec (x : crypto_bigint.uint.Uint 4#usize) :
    crypto_bigint.uint.shr.Uint.shr_vartime x 1#usize ⦃ z => u256 z = u256 x / 2 ⦄ := by
  unfold crypto_bigint.uint.shr.Uint.shr_vartime crypto_bigint.limb.Limb.BITS
    crypto_bigint.uint.shr.Uint.shr_vartime_loop1 crypto_bigint.limb.Limb.ZERO
  dsimp only
  step as ⟨s, hs⟩
  have hs : s.val = 0 := by rw [hs]
  step as ⟨m, hm⟩
  step as ⟨q, hq⟩
  have hq : q.val = 1 := by rw [hq, UScalar.val_and, hm]; simp
  step as ⟨i, hi⟩
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨n, hn⟩
  have hn : n.val = 4 := by rw [hn, hs]
  rw [ite_eq_right (by intro h; rw [h] at hq; simp at hq)]
  apply WP.spec_bind (Pₘ := fun l => ∀ k < 4,
    W l k = W x.limbs k / 2 + if k < 3 then 2^63 * (W x.limbs (k+1) % 2) else 0)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
      (inv := fun (l, i) => i.val ≤ 4 ∧ ∀ k < i.val,
        W l k = W x.limbs k / 2 + if k < 3 then 2^63 * (W x.limbs (k+1) % 2) else 0)
    · rintro ⟨l, i⟩ ⟨hi, hl⟩
      unfold crypto_bigint.uint.shr.Uint.shr_vartime_loop1.body crypto_bigint.limb.Limb.BITS
      dsimp only
      split
      · have hi4 : i.val < 4 := by scalar_tac
        step as ⟨j, hj⟩
        have hj : j.val = i.val := by omega
        step as ⟨a, ha⟩
        have ea : a.val = W x.limbs i := by rw [ha, W_get, hj]
        step as ⟨lo, hlo⟩
        have elo : lo.val = W x.limbs i / 2 := by
          rw [hlo, Nat.shiftRight_eq_div_pow, hq, ea, pow_one]
        have hB := W_lt x.limbs i
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        have hi3 : i3.val = 3 := by omega
        apply WP.spec_bind (Pₘ := fun v : U64 =>
          v.val = W x.limbs i / 2 + if i.val < 3 then 2^63 * (W x.limbs (i.val+1) % 2) else 0)
        · split <;> rename_i hsplit
          · have h3 : i.val < 3 := by clear * - hsplit hi3; scalar_tac
            step as ⟨i4, hi4⟩
            step as ⟨b, hb⟩
            have eb : b.val = W x.limbs (i.val+1) := by rw [hb, W_get, hi4, hj]
            step as ⟨i5, hi5⟩
            have hi5 : i5.val = 63 := by clear * - hi5 hq; scalar_tac
            step as ⟨c, hc⟩
            rw [ite_eq_left h3, UScalar.val_or, elo, hc, hi5, eb, Nat.shiftLeft_eq, Nat.or_comm]
            have : W x.limbs (i.val+1) * 2^63 % U64.size = 2^63 * (W x.limbs (i.val+1) % 2) := by
              simp only [U64.size, U64.numBits]; simp; omega
            rw [this, ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.add_comm]
          · have h3 : ¬ i.val < 3 := by clear * - hsplit hi3; scalar_tac
            simp only [WP.spec_ok]
            rw [ite_eq_right h3, elo]; rfl
        · intro v hv
          step as ⟨l', hl'⟩
          step as ⟨i', hi'⟩
          rw [hi', hl']
          exact ⟨by omega, W_fill _ _ _ _ (by simpa using hi4) hl hv, by omega⟩
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this] at hl
    · simp
  · intro l hl
    simp only [WP.spec_ok]
    rw [u256_eq, u256_eq, wN_four, wN_four]
    simp only
    rw [hl 0 (by omega), hl 1 (by omega), hl 2 (by omega), hl 3 (by omega)]
    simp
    omega

/-- The bit length of a number that is not zero. -/
@[step] theorem bits_vartime_spec (x : crypto_bigint.uint.Uint 4#usize) (hx : u256 x ≠ 0) :
    crypto_bigint.uint.bits.Uint.bits_vartime x ⦃ b =>
      1 ≤ b.val ∧ b.val ≤ 256 ∧ 2^(b.val-1) ≤ u256 x ∧ u256 x < 2^b.val ⦄ := by
  unfold crypto_bigint.uint.bits.Uint.bits_vartime crypto_bigint.limb.Limb.BITS
    crypto_bigint.uint.bits.Uint.bits_vartime_loop crypto_bigint.limb.bits.Limb.leading_zeros
  step as ⟨i0, hi0⟩
  apply WP.spec_bind (Pₘ := fun (y, i) => y = x ∧ i.val < 4 ∧ W x.limbs i ≠ 0 ∧
    u256 x = wN x.limbs (i.val+1))
  · apply loop.spec_decr_nat (measure := fun i => i.val)
      (inv := fun i => i.val < 4 ∧ u256 x = wN x.limbs (i.val+1))
    · intro i ⟨hi, hv⟩
      unfold crypto_bigint.uint.bits.Uint.bits_vartime_loop.body
      split
      · step as ⟨a, ha⟩
        have ea : a.val = W x.limbs i := by rw [ha, W_get]
        split
        · rename_i h0
          step as ⟨j, hj⟩
          have ej : i.val = j.val + 1 := by scalar_tac
          have h0 : W x.limbs i = 0 := by rw [← ea, h0]; rfl
          refine ⟨by omega, ?_, by omega⟩
          rw [hv, wN_succ, h0, Nat.zero_mul, Nat.add_zero, ej]
        · rename_i h0
          simp only [WP.spec_ok]
          refine ⟨by trivial, hi, ?_, hv⟩
          rw [← ea]; intro h; exact h0 (UScalar.eq_of_val_eq h)
      · have h0 : i.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        refine ⟨by trivial, hi, ?_, hv⟩
        intro h
        apply hx
        rw [hv, wN_succ, h, h0, wN_zero]; simp
    · have : i0.val = 3 := by scalar_tac
      rw [this]; exact ⟨by omega, rfl⟩
  · rintro ⟨y, i⟩ ⟨rfl, hi, h0, hv⟩
    step as ⟨a, ha⟩
    have ea : a.val = W y.limbs i := by rw [ha, W_get]
    step as ⟨j, hj⟩
    step as ⟨m, hm⟩
    rw [← ea] at h0
    have L1 := Nat.pow_log_le_self 2 h0
    have L2 := Nat.lt_pow_succ_log_self (b := 2) (by omega) a.val
    have L3 : Nat.log 2 a.val < 64 := Nat.log_lt_of_lt_pow h0 (U64_lt a)
    have lz : (core.num.U64.leading_zeros a).val = 63 - Nat.log 2 a.val := by
      have hb : a.bv ≠ 0 := by
        intro h; apply h0; simp [UScalar.val, h]
      rw [core.num.U64.leading_zeros, BitVec.leadingZeros]
      simp only [hb, ite_false, UScalar.val]
      simp
      omega
    step as ⟨z, hz⟩
    step as ⟨b, hb⟩
    have ez : (UScalar.cast UScalarTy.Usize z).val = 63 - Nat.log 2 a.val := by
      rw [UScalar.cast_val_eq, hz, lz]; apply Nat.mod_eq_of_lt
      cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *] <;> omega
    have eb : b.val = 64 * i.val + Nat.log 2 a.val + 1 := by rw [hb, ez, hm, hj]; omega
    rw [eb]
    set L := Nat.log 2 a.val
    have hw := wN_lt y.limbs i.val
    have E : u256 y = wN y.limbs i.val + a.val * 2^(64*i.val) := by rw [hv, wN_succ, ea]
    have P1 : 2^(64 * i.val + L + 1 - 1) = 2^L * 2^(64*i.val) := by
      rw [← pow_add]; congr 1; omega
    have P2 : 2^(64 * i.val + L + 1) = 2^(L+1) * 2^(64*i.val) := by
      rw [← pow_add]; congr 1; omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [P1, E]
      have := Nat.mul_le_mul_right (2^(64*i.val)) L1
      omega
    · rw [P2, E]
      have := Nat.mul_le_mul_right (2^(64*i.val)) (show a.val + 1 ≤ 2^(L+1) from L2)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega

end Library
