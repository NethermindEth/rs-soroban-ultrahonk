import FieldProof.LibraryRem
/-! What the reference wrappers in `src/reference.rs` compute, as natural numbers. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Library

/-! ## Library calls with a general modulus -/

theorem mod_lt_two (s p : ℕ) (h : s < 2 * p) : s % p = if s < p then s else s - p := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

@[step] theorem add_mod_lib_spec (x y p : U4) (hx : u256 x < u256 p) (hy : u256 y < u256 p) :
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
  have hp := u256_lt p
  have h1 := u256_lt w1
  have h2 := u256_lt w
  have hw2' := U64_lt w2
  rw [mod_lt_two (u256 x + u256 y) (u256 p) (by omega)]
  rcases bit_cases hb with ⟨_, e⟩ | ⟨_, e⟩ <;> rcases bit_cases hb1 with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
    rw [e] at hw1 hw2 <;> rw [e1] at hw2 ⊢ <;> split <;> omega

@[step] theorem sub_mod_lib_spec (x y p : U4) (hx : u256 x < u256 p) (hy : u256 y < u256 p) :
    crypto_bigint.uint.sub_mod.Uint.sub_mod x y p ⦃ z =>
      u256 z = (u256 x + u256 p - u256 y) % u256 p ⦄ := by
  unfold crypto_bigint.uint.sub_mod.Uint.sub_mod crypto_bigint.limb.Limb.ZERO
  step with sbb_spec x y 0#u64 mask_zero as ⟨w, b, hb, hw⟩
  step with from_words_spec as ⟨mk, hmk⟩
  step with bitand_spec as ⟨u, hu⟩
  have hu := masked_val p mk u b hb hmk hu
  step with wrapping_add_spec as ⟨z, hz⟩
  rw [hz, hu]
  rw [bit_zero] at hw
  have hp := u256_lt p
  have h2 := u256_lt w
  rw [mod_lt_two (u256 x + u256 p - u256 y) (u256 p) (by omega)]
  rcases bit_cases hb with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hw ⊢ <;> split <;> omega

/-! ## The reference wrappers -/

theorem r_lt : r < 2^256 := by unfold r; norm_num
theorem r_pos : r ≠ 0 := by unfold r; norm_num

@[step] theorem R_spec : reference.R ⦃ m => u256 m = r ⦄ := by
  unfold reference.R
  apply WP.spec_mono (from_words_spec _)
  intro z hz
  rw [words_of_u256, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
  simp [W, r, Array.make]

theorem valN_succ'(a : Array U32 9#usize) (n : ℕ) :
    valN a (n+1) = valN a n + limb a n * 2^(29*n) := by
  simp [valN, Finset.sum_range_succ]

theorem less_spec (x y : U4) : reference.less x y ⦃ b => (b = true ↔ u256 x < u256 y) ⦄ := by
  unfold reference.less crypto_bigint.limb.Limb.ZERO
  step with sbb_spec x y 0#u64 mask_zero as ⟨z, l, hl, h⟩
  rw [bit_zero] at h
  have := u256_lt z
  have := u256_lt x
  have := u256_lt y
  have hne : (l != 0#u64) = true ↔ l.val ≠ 0 := by
    rw [bne_iff_ne]
    exact ⟨fun h e => h (UScalar.eq_of_val_eq e), fun h e => h (by rw [e]; simp)⟩
  rw [hne]
  rcases bit_cases hl with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e'] at h <;> omega

theorem same_spec (x y : U4) : reference.same x y ⦃ b => (b = true ↔ u256 x = u256 y) ⦄ := by
  unfold reference.same
  step with less_spec as ⟨b, hb⟩
  split
  · rename_i h
    have := hb.mp h
    simp only [WP.spec_ok]
    constructor
    · intro h'; cases h'
    · intro h'; omega
  · rename_i h
    have : ¬ u256 x < u256 y := fun h' => h (hb.mpr h')
    step with less_spec as ⟨b1, hb1⟩
    cases b1 <;> simp_all <;> omega

theorem mul_mod_spec (x y : U4) :
    reference.mul_mod x y ⦃ u => u256 u = u256 x * u256 y % r ⦄ := by
  unfold reference.mul_mod
  step with mul_wide_step as ⟨p, hp⟩
  step with R_spec as ⟨m, hm⟩
  apply WP.spec_bind (const_rem_wide_spec p.1 p.2 m (by rw [hm]; exact r_pos))
  rintro ⟨q1, q2⟩ hq
  dsimp only at hq
  have e : u256 q1 = u256 x * u256 y % r := by rw [hq, hp, hm]
  simp [WP.spec_ok, e]

theorem reduce_spec (x : U4) : reference.reduce x ⦃ u => u256 u = u256 x % r ⦄ := by
  unfold reference.reduce
  step with R_spec as ⟨m, hm⟩
  apply WP.spec_bind (const_rem_spec x m (by rw [hm]; exact r_pos))
  rintro ⟨q1, q2⟩ hq
  dsimp only at hq
  have e : u256 q1 = u256 x % r := by rw [hq, hm]
  simp [WP.spec_ok, e]

theorem add_mod_spec (x y : U4) (hx : u256 x < r) (hy : u256 y < r) :
    reference.add_mod x y ⦃ u => u256 u = (u256 x + u256 y) % r ⦄ := by
  unfold reference.add_mod
  step with R_spec as ⟨m, hm⟩
  rw [← hm] at hx hy ⊢
  exact add_mod_lib_spec x y m hx hy

theorem sub_mod_spec (x y : U4) (hx : u256 x < r) (hy : u256 y < r) :
    reference.sub_mod x y ⦃ u => u256 u = (u256 x + r - u256 y) % r ⦄ := by
  unfold reference.sub_mod
  step with R_spec as ⟨m, hm⟩
  rw [← hm] at hx hy ⊢
  exact sub_mod_lib_spec x y m hx hy

end Library
