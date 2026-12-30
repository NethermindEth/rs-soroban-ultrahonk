module
public import FieldProof.Words
/-! What the crypto-bigint calls in `src/claim.rs` compute, as natural numbers. -/
@[expose] public section
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Library

/-- A library integer with four words. -/
abbrev U4 := crypto_bigint.uint.Uint 4#usize

/-- A borrow word is zero or all ones. -/
def Mask (c : U64) : Prop := c.val = 0 ∨ c.val = 2^64 - 1
/-- The bit that a borrow word stands for. -/
def bit (c : U64) : ℕ := c.val / 2^63

theorem bit_cases {c : U64} (h : Mask c) :
    (c.val = 0 ∧ bit c = 0) ∨ (c.val = 2^64 - 1 ∧ bit c = 1) := by
  unfold bit; rcases h with h | h <;> simp [h]

theorem mask_zero : Mask 0#u64 := Or.inl rfl
theorem bit_zero : bit 0#u64 = 0 := by simp [bit]

/-! ## One word -/

@[step] theorem limb_adc_spec (a b c : U64) (hc : c.val ≤ 1) :
    crypto_bigint.limb.add.Limb.adc a b c ⦃ w d =>
      d.val ≤ 1 ∧ w.val + 2^64 * d.val = a.val + b.val + c.val ⦄ := by
  unfold crypto_bigint.limb.add.Limb.adc crypto_bigint.limb.Limb.BITS
  have ha := U64_lt a
  have hb := U64_lt b
  step*
  simp [Nat.shiftRight_eq_div_pow, UScalar.cast_val_eq, *] at *
  omega

@[step] theorem limb_sbb_spec (a b c : U64) :
    crypto_bigint.limb.sub.Limb.sbb a b c ⦃ w d =>
      Mask d ∧ w.val + b.val + bit c = a.val + 2^64 * bit d ⦄ := by
  unfold crypto_bigint.limb.sub.Limb.sbb crypto_bigint.limb.Limb.BITS Mask bit
  have ha := U64_lt a
  have hb := U64_lt b
  have hc := U64_lt c
  step*
  simp [Nat.shiftRight_eq_div_pow, U128.size, U128.numBits,
    UScalar.cast_val_eq, *] at *
  omega

/-! ## Conversions between words and `U256` -/

@[step] theorem from_words_spec (a : Array U64 4#usize) :
    crypto_bigint.uint.Uint.from_words a ⦃ z => ∀ k < 4, W z.limbs k = W a k ⦄ := by
  unfold crypto_bigint.uint.Uint.from_words crypto_bigint.uint.Uint.from_words_loop
  apply WP.spec_bind (Pₘ := fun z => ∀ k < 4, W z k = W a k)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
      (inv := fun (l, i) => i.val ≤ 4 ∧ ∀ k < i.val, W l k = W a k)
    · rintro ⟨l, i⟩ ⟨hi, hl⟩
      unfold crypto_bigint.uint.Uint.from_words_loop.body
      dsimp only
      split
      · have hi4 : i.val < 4 := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨l', hl'⟩
        step as ⟨i', hi'⟩
        rw [hi', hl']
        exact ⟨by omega, W_fill _ _ _ _ hi4 hl (by rw [hx, W_get]), by omega⟩
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this] at hl
    · simp
  · intro z hz; simpa using hz

@[step] theorem to_words_spec (x : U4) :
    crypto_bigint.uint.Uint.to_words x ⦃ a => ∀ k < 4, W a k = W x.limbs k ⦄ := by
  unfold crypto_bigint.uint.Uint.to_words crypto_bigint.uint.Uint.to_words_loop
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
    (inv := fun (l, i) => i.val ≤ 4 ∧ ∀ k < i.val, W l k = W x.limbs k)
  · rintro ⟨l, i⟩ ⟨hi, hl⟩
    unfold crypto_bigint.uint.Uint.to_words_loop.body
    dsimp only
    split
    · have hi4 : i.val < 4 := by scalar_tac
      step as ⟨v, hv⟩
      step as ⟨l', hl'⟩
      step as ⟨i', hi'⟩
      rw [hi', hl']
      exact ⟨by omega, W_fill _ _ _ _ hi4 hl (by rw [hv, W_get]), by omega⟩
    · have : i.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this] at hl
  · simp

/-! ## Four words -/

@[step] theorem adc_spec (x y : U4) (c : U64) (hc : c.val ≤ 1) :
    crypto_bigint.uint.add.Uint.adc x y c ⦃ z d =>
      d.val ≤ 1 ∧ u256 z + 2^256 * d.val = u256 x + u256 y + c.val ⦄ := by
  unfold crypto_bigint.uint.add.Uint.adc crypto_bigint.uint.add.Uint.adc_loop
  apply WP.spec_bind (Pₘ := fun (d, l) =>
    d.val ≤ 1 ∧ wN l 4 + 2^256 * d.val = u256 x + u256 y + c.val)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.2.val)
      (inv := fun (d, l, i) => i.val ≤ 4 ∧ d.val ≤ 1 ∧
        wN l i.val + d.val * 2^(64*i.val) = wN x.limbs i.val + wN y.limbs i.val + c.val)
    · rintro ⟨d, l, i⟩ ⟨hi, hd, hl⟩
      unfold crypto_bigint.uint.add.Uint.adc_loop.body
      dsimp only
      split
      · have hi4 : i.val < 4 := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have ea : a.val = W x.limbs i := by rw [ha, W_get]
        have eb : b.val = W y.limbs i := by rw [hb, W_get]
        step as ⟨w, e, he, hw⟩
        step as ⟨l', hl'⟩
        step as ⟨i', hi'⟩
        rw [hi', hl']
        refine ⟨by omega, he, ?_, by omega⟩
        rw [wN_succ, wN_succ, wN_succ, wN_set, W_set_eq _ _ _ hi4, ← ea, ← eb]
        have h3 : 2^(64*(i.val+1)) = 2^64 * 2^(64*i.val) := by ring
        rw [h3]
        linear_combination hl + 2^(64*i.val) * hw
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at hl
        exact ⟨hd, by unfold u256; omega⟩
    · simp [wN, hc]
  · rintro ⟨d, l⟩ h; simpa [u256] using h

@[step] theorem sbb_spec (x y : U4) (c : U64) (hc : Mask c) :
    crypto_bigint.uint.sub.Uint.sbb x y c ⦃ z d =>
      Mask d ∧ u256 z + u256 y + bit c = u256 x + 2^256 * bit d ⦄ := by
  unfold crypto_bigint.uint.sub.Uint.sbb crypto_bigint.uint.sub.Uint.sbb_loop
  apply WP.spec_bind (Pₘ := fun (d, l) =>
    Mask d ∧ wN l 4 + u256 y + bit c = u256 x + 2^256 * bit d)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.2.val)
      (inv := fun (d, l, i) => i.val ≤ 4 ∧ Mask d ∧
        wN l i.val + wN y.limbs i.val + bit c = wN x.limbs i.val + bit d * 2^(64*i.val))
    · rintro ⟨d, l, i⟩ ⟨hi, hd, hl⟩
      unfold crypto_bigint.uint.sub.Uint.sbb_loop.body
      dsimp only
      split
      · have hi4 : i.val < 4 := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        have ea : a.val = W x.limbs i := by rw [ha, W_get]
        have eb : b.val = W y.limbs i := by rw [hb, W_get]
        step as ⟨w, e, he, hw⟩
        step as ⟨l', hl'⟩
        step as ⟨i', hi'⟩
        rw [hi', hl']
        refine ⟨by omega, he, ?_, by omega⟩
        rw [wN_succ, wN_succ, wN_succ, wN_set, W_set_eq _ _ _ hi4, ← ea, ← eb]
        have h3 : 2^(64*(i.val+1)) = 2^64 * 2^(64*i.val) := by ring
        rw [h3]
        linear_combination hl + 2^(64*i.val) * hw
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at hl
        exact ⟨hd, by unfold u256; omega⟩
    · simp [wN, hc]
  · rintro ⟨d, l⟩ h; simpa [u256] using h

@[step] theorem wrapping_add_spec (x y : U4) :
    crypto_bigint.uint.add.Uint.wrapping_add x y ⦃ z => u256 z = (u256 x + u256 y) % 2^256 ⦄ := by
  unfold crypto_bigint.uint.add.Uint.wrapping_add crypto_bigint.limb.Limb.ZERO
  step with adc_spec as ⟨z, d, hd, h⟩
  have := wN_lt z.limbs
  simp at h
  unfold u256 at *
  omega

@[step] theorem bitand_spec (a b : U4) :
    crypto_bigint.uint.bit_and.Uint.bitand a b ⦃ z =>
      ∀ k < 4, W z.limbs k = W a.limbs k &&& W b.limbs k ⦄ := by
  unfold crypto_bigint.uint.bit_and.Uint.bitand crypto_bigint.uint.bit_and.Uint.bitand_loop
  apply WP.spec_bind (Pₘ := fun z => ∀ k < 4, W z k = W a.limbs k &&& W b.limbs k)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
      (inv := fun (l, i) => i.val ≤ 4 ∧ ∀ k < i.val, W l k = W a.limbs k &&& W b.limbs k)
    · rintro ⟨l, i⟩ ⟨hi, hl⟩
      unfold crypto_bigint.uint.bit_and.Uint.bitand_loop.body crypto_bigint.limb.bit_and.Limb.bitand
      dsimp only
      split
      · have hi4 : i.val < 4 := by scalar_tac
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step as ⟨v, hv⟩
        step as ⟨l', hl'⟩
        step as ⟨i', hi'⟩
        rw [hi', hl']
        refine ⟨by omega, W_fill _ _ _ _ hi4 hl ?_, by omega⟩
        rw [hv, UScalar.val_and, hx, hy, W_get, W_get]
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this] at hl
    · simp
  · intro z hz; simpa using hz

/-- `p & mask`, for a mask that repeats a borrow word. -/
theorem masked_val (p m z : U4) (c : U64) (hc : Mask c)
    (hm : ∀ k < 4, W m.limbs k = W (Array.repeat 4#usize c) k)
    (hz : ∀ k < 4, W z.limbs k = W p.limbs k &&& W m.limbs k) : u256 z = bit c * u256 p := by
  have e : ∀ k < 4, W z.limbs k = bit c * W p.limbs k := by
    intro k hk
    rw [hz k hk, hm k hk, W_repeat _ _ (by simpa using hk)]
    rcases bit_cases hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [h, h']
    · rw [h, h', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (W_lt _ _), Nat.one_mul]
  unfold u256
  rw [wN_four, wN_four, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  ring

theorem mod_lt_two (s p : ℕ) (h : s < 2 * p) : s % p = if s < p then s else s - p := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

end Library

open Library in
/-- crypto-bigint's `add_mod` returns `(x + y) mod p` for `x` and `y` below `p`. -/
@[step] theorem add_mod_spec (x y p : Library.U4) (hx : u256 x < u256 p) (hy : u256 y < u256 p) :
    crypto_bigint.uint.add_mod.Uint.add_mod x y p ⦃ z => u256 z = (u256 x + u256 y) % u256 p ⦄ := by
  unfold crypto_bigint.uint.add_mod.Uint.add_mod crypto_bigint.limb.Limb.ZERO
  step with adc_spec x y 0#u64 (by simp) as ⟨w, c, hc, hw⟩
  step with sbb_spec w p 0#u64 mask_zero as ⟨w1, b, hb, hw1⟩
  step with limb_sbb_spec c 0#u64 b as ⟨w2, b1, hb1, hw2⟩
  step with from_words_spec as ⟨mk, hmk⟩
  step with bitand_spec as ⟨u, hu⟩
  have hu := masked_val p mk u b1 hb1 hmk hu
  step with wrapping_add_spec as ⟨z, hz⟩
  rw [hz, hu]
  rw [bit_zero] at hw1
  have hp := wN_lt p.limbs
  have h1 := wN_lt w1.limbs
  have h2 := wN_lt w.limbs
  have hw2' := U64_lt w2
  unfold u256 at *
  rw [mod_lt_two (wN x.limbs 4 + wN y.limbs 4) (wN p.limbs 4) (by omega)]
  rcases bit_cases hb with ⟨_, e⟩ | ⟨_, e⟩ <;> rcases bit_cases hb1 with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rw [e] at hw1 hw2 <;> rw [e1] at hw2 ⊢ <;> split <;> omega
