import FieldProof.Library
import FieldProof.CarryArith
import FieldProof.CarryCmp
import FieldProof.CarryWords
import FieldProof.Products
import FieldProof.Extraction.Funs
/-! Constants of crypto-bigint, and arithmetic modulo `r` that the proofs share. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Claims

/-- A library integer with four words. -/
abbrev U4 := crypto_bigint.uint.Uint 4#usize

theorem modEq_iff_cast (x y : ℕ) : x ≡ y [MOD r] ↔ (x : ZMod r) = y :=
  (ZMod.natCast_eq_natCast_iff x y r).symm

theorem r_cast : ((r : ℕ) : ZMod r) = 0 := ZMod.natCast_self r

theorem u256_zero_of (z : U4) (h : ∀ k < 4, Library.W z.limbs k = 0) : u256 z = 0 := by
  rw [Library.words_of_u256, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
  rfl

@[step] theorem one_spec : crypto_bigint.uint.Uint.ONE 4#usize ⦃ z => u256 z = 1 ⦄ := by
  unfold crypto_bigint.uint.Uint.ONE crypto_bigint.uint.from.Uint.from_u8
    crypto_bigint.limb.Limb.ZERO
  step*
  simp [u256, word, Finset.sum_range_succ, *]

theorem zero_spec : crypto_bigint.uint.Uint.ZERO 4#usize ⦃ z => u256 z = 0 ⦄ :=
  WP.spec_mono Library.uint_zero_spec (fun z hz => u256_zero_of z hz)

theorem lt_r_of_mod (x : ℕ) : x % r < r := Nat.mod_lt _ (by unfold r; norm_num)

/-- The `sub_mod` result as an element of `ZMod r`. -/
theorem sub_cast (x y : ℕ) : (((x % r + r - y % r : ℕ)) : ZMod r) = x - y := by
  have : y % r ≤ x % r + r := by have := lt_r_of_mod y; omega
  rw [Nat.cast_sub this]
  push_cast [ZMod.natCast_mod, r_cast]
  ring

/-- The number of a library integer built from four words. -/
theorem u256_of_words (z : U4) (w : Array U64 4#usize) (h : ∀ k < 4, Library.W z.limbs k = Library.W w k) :
    u256 z = ∑ i ∈ Finset.range 4, (w.val[i]!).val * 2^(64*i) := by
  rw [Library.u256_eq]; unfold Library.wN
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (by simpa using hk)]; rfl

end Claims
