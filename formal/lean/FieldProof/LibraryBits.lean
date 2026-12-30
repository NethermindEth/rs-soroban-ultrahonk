import FieldProof.Mathlib
import FieldProof.Defs
/-! crypto-bigint on words and on four-word arrays: `adc`, `sbb`, `mac`, selection, masks. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Library

/-! ## Arrays of words -/

/-- Word `k` of an array, as a number. -/
def W {n : Usize} (a : Array U64 n) (k : ℕ) : ℕ := (a.val[k]!).val
/-- Value of the first `m` words, base `2^64`. -/
def wN {n : Usize} (a : Array U64 n) (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, W a k * 2^(64*k)

theorem u256_eq (x : crypto_bigint.uint.Uint 4#usize) : u256 x = wN x.limbs 4 := rfl

theorem U64_lt (a : U64) : a.val < 2^64 := by scalar_tac

theorem W_lt {n : Usize} (a : Array U64 n) (k : ℕ) : W a k < 2^64 := U64_lt _

theorem wN_succ {n : Usize} (a : Array U64 n) (m : ℕ) :
    wN a (m+1) = wN a m + W a m * 2^(64*m) := by
  simp [wN, Finset.sum_range_succ]

theorem wN_zero {n : Usize} (a : Array U64 n) : wN a 0 = 0 := by simp [wN]

theorem wN_four {n : Usize} (a : Array U64 n) :
    wN a 4 = W a 0 + W a 1 * 2^64 + W a 2 * 2^128 + W a 3 * 2^192 := by
  simp [wN, Finset.sum_range_succ]

theorem wN_congr {n m : Usize} (a : Array U64 n) (b : Array U64 m) (k : ℕ)
    (h : ∀ j < k, W a j = W b j) : wN a k = wN b k := by
  unfold wN
  exact Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]

theorem wN_lt {n : Usize} (a : Array U64 n) (m : ℕ) : wN a m < 2^(64*m) := by
  induction m with
  | zero => simp [wN]
  | succ m ih =>
    rw [wN_succ]
    have h2 := W_lt a m
    have h3 : 2^(64*(m+1)) = 2^64 * 2^(64*m) := by ring
    have h4 : (W a m + 1) * 2^(64*m) ≤ 2^64 * 2^(64*m) := Nat.mul_le_mul_right _ h2
    rw [h3]; rw [Nat.add_mul] at h4; omega

theorem u256_lt (x : crypto_bigint.uint.Uint 4#usize) : u256 x < 2^256 := wN_lt x.limbs 4

theorem W_get {n : Usize} (a : Array U64 n) (i : ℕ) (h : i < a.val.length) :
    (a.val[i]).val = W a i := by
  unfold W; rw [getElem!_pos a.val i h]

theorem W_set_ne {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (k : ℕ) (h : k ≠ i.val) :
    W (a.set i x) k = W a k := by
  unfold W
  have := Array.getElem!_Nat_set_ne a i k x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  rw [this]

theorem W_set_eq {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (h : i.val < n.val) :
    W (a.set i x) i.val = x.val := by
  unfold W; simp [h]

theorem wN_set {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (m : ℕ) (h : m ≤ i.val) :
    wN (a.set i x) m = wN a m :=
  wN_congr _ _ _ fun j hj => W_set_ne _ _ _ _ (by omega)

theorem W_repeat {n : Usize} (x : U64) (k : ℕ) (h : k < n.val) :
    W (Array.repeat n x) k = x.val := by
  unfold W; simp [h]

/-- The next word of an array that a loop fills upwards. -/
theorem W_fill {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (f : ℕ → ℕ)
    (hi : i.val < n.val) (h : ∀ k < i.val, W a k = f k) (hx : x.val = f i.val) :
    ∀ k < i.val + 1, W (a.set i x) k = f k := by
  intro k hk
  by_cases e : k = i.val
  · subst e; rw [W_set_eq _ _ _ hi, hx]
  · rw [W_set_ne _ _ _ _ e]; exact h k (by omega)

/-! ## One word -/

/-- A borrow word is zero or all ones. -/
def Mask (c : U64) : Prop := c.val = 0 ∨ c.val = 2^64 - 1
/-- The bit that a borrow word stands for. -/
def bit (c : U64) : ℕ := c.val / 2^63

theorem bit_cases {c : U64} (h : Mask c) :
    (c.val = 0 ∧ bit c = 0) ∨ (c.val = 2^64 - 1 ∧ bit c = 1) := by
  unfold bit; rcases h with h | h <;> simp [h]

theorem mask_zero : Mask 0#u64 := Or.inl rfl
theorem bit_zero : bit 0#u64 = 0 := by simp [bit]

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

@[step] theorem limb_mac_spec (a b c d : U64) :
    crypto_bigint.limb.mul.Limb.mac a b c d ⦃ w e =>
      w.val + 2^64 * e.val = a.val + b.val * c.val + d.val ⦄ := by
  have ha := U64_lt a
  have hb := U64_lt b
  have hc := U64_lt c
  have hd := U64_lt d
  have h : b.val * c.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  unfold crypto_bigint.limb.mul.Limb.mac crypto_bigint.limb.Limb.BITS
  step as ⟨a', ea⟩
  step as ⟨b', eb⟩
  step as ⟨c', ec⟩
  step as ⟨d', ed⟩
  have ea' : a'.val = a.val := by rw [ea]; simp
  have eb' : b'.val = b.val := by rw [eb]; simp
  have ec' : c'.val = c.val := by rw [ec]; simp
  have ed' : d'.val = d.val := by rw [ed]; simp
  rw [← eb', ← ec'] at h ⊢
  step as ⟨p, hp⟩
  step as ⟨q, hq⟩
  step as ⟨t, ht⟩
  step as ⟨l, hl⟩
  step as ⟨s, hs⟩
  step as ⟨u, hu⟩
  have e1 : l.val = t.val % 2^64 := by rw [hl]; simp [UScalar.cast_val_eq]
  have e2 : u.val = t.val / 2^64 % 2^64 := by
    rw [hu, UScalar.cast_val_eq, hs, Nat.shiftRight_eq_div_pow]; simp
  omega

theorem MAX_eq : core.num.U64.MAX = 18446744073709551615#u64 := by
  apply UScalar.eq_of_val_eq
  simp [core.num.U64.MAX, U64.rMax]

@[step] theorem from_mask_spec (c : U64) (h : Mask c) :
    crypto_bigint.ct_choice.CtChoice.from_mask c ⦃ d => d = c ⦄ := by
  unfold crypto_bigint.ct_choice.CtChoice.from_mask crypto_bigint.ct_choice.CtChoice.FALSE
    crypto_bigint.ct_choice.CtChoice.TRUE
  dsimp only
  split
  · simp
  · rename_i h0
    have h1 : c = core.num.U64.MAX := by
      rw [MAX_eq]
      rcases h with h | h
      · exact absurd (UScalar.eq_of_val_eq h) h0
      · exact UScalar.eq_of_val_eq h
    rw [h1, massert, ite_eq_left rfl]; simp

@[step] theorem limb_select_spec (a b c : U64) (h : Mask c) :
    crypto_bigint.limb.cmp.Limb.ct_select a b c ⦃ d => d = if bit c = 0 then a else b ⦄ := by
  unfold crypto_bigint.limb.cmp.Limb.ct_select crypto_bigint.ct_choice.CtChoice.select
  step as ⟨x, h1, h2⟩
  step as ⟨y, h3, h4⟩
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_xor, h3, UScalar.val_and, h1, UScalar.val_xor]
  rcases bit_cases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h, h']
  · have h6 := Nat.and_two_pow_sub_one_eq_mod (a.val ^^^ b.val) 64
    have h5 := Nat.xor_lt_two_pow (U64_lt a) (U64_lt b)
    rw [h, h', Nat.land_comm, h6, Nat.mod_eq_of_lt h5, ← Nat.xor_assoc, Nat.xor_self,
      Nat.zero_xor]
    simp

/-! ## Small constructors -/

@[step] theorem uint_zero_spec :
    crypto_bigint.uint.Uint.ZERO 4#usize ⦃ z => ∀ k < 4, W z.limbs k = 0 ⦄ := by
  unfold crypto_bigint.uint.Uint.ZERO crypto_bigint.uint.from.Uint.from_u8
    crypto_bigint.limb.Limb.ZERO
  step*
  intro k hk
  interval_cases k <;> simp [W, *]

theorem u256_of_zero (z : crypto_bigint.uint.Uint 4#usize) (h : ∀ k < 4, W z.limbs k = 0) :
    u256 z = 0 := by
  rw [u256_eq, wN_four]; simp [h]

@[step] theorem from_u32_spec (n : U32) :
    crypto_bigint.uint.from.Uint.from_u32 4#usize n ⦃ z => u256 z = n.val ⦄ := by
  unfold crypto_bigint.uint.from.Uint.from_u32 crypto_bigint.limb.Limb.ZERO
  step*
  simp [u256, word, Finset.sum_range_succ, *]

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

/-! ## Four words: addition, subtraction, selection -/

@[step] theorem adc_spec (x y : crypto_bigint.uint.Uint 4#usize) (c : U64) (hc : c.val ≤ 1) :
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
        rw [wN_succ, wN_succ, wN_succ, wN_set _ _ _ _ le_rfl, W_set_eq _ _ _ hi4, ← ea, ← eb]
        have h3 : 2^(64*(i.val+1)) = 2^64 * 2^(64*i.val) := by ring
        rw [h3]
        linear_combination hl + 2^(64*i.val) * hw
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at hl
        exact ⟨hd, by rw [u256_eq, u256_eq]; omega⟩
    · simp [wN_zero, hc]
  · rintro ⟨d, l⟩ h; simpa [u256_eq] using h

@[step] theorem sbb_spec (x y : crypto_bigint.uint.Uint 4#usize) (c : U64) (hc : Mask c) :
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
        rw [wN_succ, wN_succ, wN_succ, wN_set _ _ _ _ le_rfl, W_set_eq _ _ _ hi4, ← ea, ← eb]
        have h3 : 2^(64*(i.val+1)) = 2^64 * 2^(64*i.val) := by ring
        rw [h3]
        linear_combination hl + 2^(64*i.val) * hw
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at hl
        exact ⟨hd, by rw [u256_eq, u256_eq]; omega⟩
    · simp [wN_zero, hc]
  · rintro ⟨d, l⟩ h; simpa [u256_eq] using h

@[step] theorem wrapping_add_spec (x y : crypto_bigint.uint.Uint 4#usize) :
    crypto_bigint.uint.add.Uint.wrapping_add x y ⦃ z =>
      u256 z = (u256 x + u256 y) % 2^256 ⦄ := by
  unfold crypto_bigint.uint.add.Uint.wrapping_add crypto_bigint.limb.Limb.ZERO
  step with adc_spec as ⟨z, d, hd, h⟩
  have := u256_lt z
  simp at h
  omega

@[step] theorem ct_select_spec (a b : crypto_bigint.uint.Uint 4#usize) (c : U64) (hc : Mask c) :
    crypto_bigint.uint.cmp.Uint.ct_select a b c ⦃ z =>
      u256 z = if bit c = 0 then u256 a else u256 b ⦄ := by
  unfold crypto_bigint.uint.cmp.Uint.ct_select crypto_bigint.uint.cmp.Uint.ct_select_loop
  apply WP.spec_bind (Pₘ := fun z =>
    ∀ k < 4, W z k = if bit c = 0 then W a.limbs k else W b.limbs k)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
      (inv := fun (l, i) => i.val ≤ 4 ∧
        ∀ k < i.val, W l k = if bit c = 0 then W a.limbs k else W b.limbs k)
    · rintro ⟨l, i⟩ ⟨hi, hl⟩
      unfold crypto_bigint.uint.cmp.Uint.ct_select_loop.body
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
        rw [hv]; split
        · rw [hx, W_get]
        · rw [hy, W_get]
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this] at hl
    · simp
  · intro z hz
    simp only [WP.spec_ok, u256_eq]
    split
    · exact wN_congr _ _ _ fun j hj => by simp [hz j hj, *]
    · exact wN_congr _ _ _ fun j hj => by simp [hz j hj, *]

@[step] theorem bitand_spec (a b : crypto_bigint.uint.Uint 4#usize) :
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

@[step] theorem bitor_spec (a b : crypto_bigint.uint.Uint 4#usize) :
    crypto_bigint.uint.bit_or.Uint.bitor a b ⦃ z =>
      ∀ k < 4, W z.limbs k = W a.limbs k ||| W b.limbs k ⦄ := by
  unfold crypto_bigint.uint.bit_or.Uint.bitor crypto_bigint.uint.bit_or.Uint.bitor_loop
  apply WP.spec_bind (Pₘ := fun z => ∀ k < 4, W z k = W a.limbs k ||| W b.limbs k)
  · apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
      (inv := fun (l, i) => i.val ≤ 4 ∧ ∀ k < i.val, W l k = W a.limbs k ||| W b.limbs k)
    · rintro ⟨l, i⟩ ⟨hi, hl⟩
      unfold crypto_bigint.uint.bit_or.Uint.bitor_loop.body crypto_bigint.limb.bit_or.Limb.bitor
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
        rw [hv, UScalar.val_or, hx, hy, W_get, W_get]
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rwa [this] at hl
    · simp
  · intro z hz; simpa using hz

/-- `p & mask`, for a mask that repeats a borrow word. -/
theorem masked_val (p m z : crypto_bigint.uint.Uint 4#usize) (c : U64) (hc : Mask c)
    (hm : ∀ k < 4, W m.limbs k = W (Array.repeat 4#usize c) k)
    (hz : ∀ k < 4, W z.limbs k = W p.limbs k &&& W m.limbs k) : u256 z = bit c * u256 p := by
  have e : ∀ k < 4, W z.limbs k = bit c * W p.limbs k := by
    intro k hk
    rw [hz k hk, hm k hk, W_repeat _ _ (by simpa using hk)]
    rcases bit_cases hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [h, h']
    · rw [h, h', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (W_lt _ _), Nat.one_mul]
  rw [u256_eq, u256_eq, wN_four, wN_four, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega)]
  ring

end Library
