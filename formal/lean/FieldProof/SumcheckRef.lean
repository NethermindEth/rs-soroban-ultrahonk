import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
/-! Specs of the reference sumcheck arithmetic in `src/reference_sumcheck.rs`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck

open Claims (U4)

/-- `x^(r-2)` is the inverse in `F` (`0` maps to `0`). -/
theorem pow_r_sub_two (x : F) : x ^ (r - 2) = x⁻¹ := by
  rcases eq_or_ne x 0 with h | h
  · subst h; rw [inv_zero, zero_pow (by unfold r; norm_num)]
  · have h1 : x ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
    have e : r - 1 = (r - 2) + 1 := by unfold r; norm_num
    rw [e, pow_succ] at h1
    exact eq_inv_of_mul_eq_one_left h1

/-- Reduction modulo `r` keeps the cast to `F`. -/
theorem cast_mod (n : ℕ) : ((n % r : ℕ) : F) = n := ZMod.natCast_mod n r

/-- `mul_mod` in `F`. -/
theorem mul_mod_F (x y : U4) :
    reference.mul_mod x y ⦃ z => u256 z < r ∧ (u256 z : F) = u256 x * u256 y ⦄ :=
  spec_mono (Library.mul_mod_spec x y) fun z hz => by
    rw [hz]; exact ⟨Claims.lt_r_of_mod _, by rw [cast_mod]; push_cast; rfl⟩

/-- `add_mod` in `F`. -/
theorem add_mod_F (x y : U4) (hx : u256 x < r) (hy : u256 y < r) :
    reference.add_mod x y ⦃ z => u256 z < r ∧ (u256 z : F) = u256 x + u256 y ⦄ :=
  spec_mono (Library.add_mod_spec x y hx hy) fun z hz => by
    rw [hz]; exact ⟨Claims.lt_r_of_mod _, by rw [cast_mod]; push_cast; rfl⟩

/-- `sub_mod` in `F`. -/
theorem sub_mod_F (x y : U4) (hx : u256 x < r) (hy : u256 y < r) :
    reference.sub_mod x y ⦃ z => u256 z < r ∧ (u256 z : F) = u256 x - u256 y ⦄ :=
  spec_mono (Library.sub_mod_spec x y hx hy) fun z hz => by
    refine ⟨by rw [hz]; exact Claims.lt_r_of_mod _, ?_⟩
    rw [hz, cast_mod, ← Claims.sub_cast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- `from_u32 1` is one. -/
theorem one_F : crypto_bigint.uint.from.Uint.from_u32 4#usize 1#u32 ⦃ z =>
    u256 z < r ∧ (u256 z : F) = 1 ⦄ :=
  spec_mono (Library.from_u32_spec 1#u32) fun z hz => by
    rw [hz]; exact ⟨by simp; unfold r; norm_num, by simp⟩

-- The input bounds stay in the statement for callers; `mul_mod` does not need `hp` or `hu`.
set_option linter.unusedVariables false in
/-- `partially_evaluate_pow` computes `powNext` in `F`. -/
theorem ref_pow_spec (g p u : U4) (hg : u256 g < r) (hp : u256 p < r) (hu : u256 u < r) :
    reference_sumcheck.partially_evaluate_pow g p u ⦃ z => u256 z < r ∧
      (u256 z : F) = powNext (u256 g : F) (u256 p : F) (u256 u : F) ⦄ := by
  unfold reference_sumcheck.partially_evaluate_pow
  apply spec_bind one_F; rintro o ⟨ho, ho'⟩
  apply spec_bind (sub_mod_F g o hg ho); rintro a ⟨ha, ha'⟩
  apply spec_bind (mul_mod_F u a); rintro b ⟨hb, hb'⟩
  apply spec_bind (add_mod_F o b ho hb); rintro c ⟨hc, hc'⟩
  apply spec_mono (mul_mod_F p c); rintro z ⟨hz, hz'⟩
  refine ⟨hz, ?_⟩
  rw [hz', hc', hb', ha', ho', powNext]

/-- `2^261` is not zero in `F`. -/
theorem Rm_ne : Rm ≠ 0 := by
  unfold Rm
  refine pow_ne_zero _ ?_
  have : ((2 : ℕ) : F) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; unfold r; norm_num
  simpa using this

/-- Setting entry `i` of an array of library integers leaves every other entry. -/
theorem get_set_ne {n : Usize} (a : Array U4 n) (i : Usize) (x : U4) (k : ℕ) (h : k ≠ i.val) :
    (a.set i x).val[k]! = a.val[k]! := by
  have := Array.getElem!_Nat_set_ne a i k x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  exact this

/-- Setting entry `i` of an array of library integers puts `x` there. -/
theorem get_set_eq {n : Usize} (a : Array U4 n) (i : Usize) (x : U4) (h : i.val < n.val) :
    (a.set i x).val[i.val]! = x := by
  simp [h]

/-- Word `k` of `r - 2`, least significant first. -/
def Ew (k : ℕ) : ℕ :=
  if k = 0 then 4891460686036598783 else if k = 1 then 2896914383306846353
  else if k = 2 then 13281191951274694749 else 3486998266802970665

set_option maxRecDepth 20000 in
/-- Bit `i` of `r - 2` read from its words. -/
theorem bits_E : ∀ i < 256, (Ew (i / 64) >>> (i % 64)) % 2 = (r - 2) / 2 ^ i % 2 := by
  decide

/-- The words of `reference_sumcheck.R_MINUS_2`. -/
theorem R_MINUS_2_val (k : ℕ) (hk : k < 4) :
    (reference_sumcheck.R_MINUS_2.val[k]!).val = Ew k := by
  interval_cases k <;> simp [reference_sumcheck.R_MINUS_2, Ew]

/-- One square-and-multiply step on the exponent `(r - 2) / 2^i`. -/
theorem exp_step (i : ℕ) (hi : 0 < i) :
    (r - 2) / 2 ^ (i - 1) = 2 * ((r - 2) / 2 ^ i) + (r - 2) / 2 ^ (i - 1) % 2 := by
  have e : (r - 2) / 2 ^ i = (r - 2) / 2 ^ (i - 1) / 2 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel hi]
  rw [e]; omega

/-- `inverse x` is below `r` and holds `x^(r-2)` in `F`. -/
theorem inverse_spec (x : U4) :
    reference_sumcheck.inverse x ⦃ y =>
      u256 y < r ∧ (u256 y : F) = (u256 x : F) ^ (r - 2) ⦄ := by
  unfold reference_sumcheck.inverse reference_sumcheck.inverse_loop
  step with one_F as ⟨a0, ha0, ha0'⟩
  apply loop.spec_decr_nat (measure := fun s => s.2.val)
    (inv := fun s => s.2.val ≤ 256 ∧ u256 s.1 < r ∧
      (u256 s.1 : F) = (u256 x : F) ^ ((r - 2) / 2 ^ s.2.val))
  · rintro ⟨acc, i⟩ ⟨hi, hacc, hacc'⟩
    unfold reference_sumcheck.inverse_loop.body
    dsimp only at hi hacc hacc' ⊢
    split
    · step as ⟨i1, hi1⟩
      step with mul_mod_F acc acc as ⟨a1, ha1, ha1'⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3'⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      have hi256 : i1.val < 256 := by omega
      have hbit : i6.val = (r - 2) / 2 ^ i1.val % 2 := by
        rw [← bits_E _ hi256, ← R_MINUS_2_val _ (by omega), hi6, UScalar.val_and,
          show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hi5, hi3', ← hi2, ← hi4,
          getElem!_pos reference_sumcheck.R_MINUS_2.val i2.val (by scalar_tac)]
      have hexp := exp_step i.val (by omega)
      rw [← hi1] at hexp
      have hlt2 : i6.val < 2 := by rw [hbit]; omega
      split
      · rename_i h6
        have h1 : i6.val = 1 := by rw [h6]; rfl
        step with mul_mod_F a1 x as ⟨a2, ha2, ha2'⟩
        refine ⟨by omega, ha2, ?_, by omega⟩
        rw [ha2', ha1', hacc', hexp, ← hbit, h1]; ring
      · rename_i h6
        have h0 : i6.val = 0 := by
          have : i6.val ≠ 1 := fun e => h6 (UScalar.eq_of_val_eq e)
          omega
        simp only [spec_ok]
        refine ⟨by omega, ha1, ?_, by omega⟩
        rw [ha1', hacc', hexp, ← hbit, h0]; ring
    · have : i.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hacc'
      exact ⟨hacc, by simpa using hacc'⟩
  · refine ⟨by simp, ha0, ?_⟩
    rw [ha0']
    have : (r - 2) / 2 ^ (256#usize).val = 0 := by simp; unfold r; norm_num
    rw [this, pow_zero]

/-- A number below `r` is zero exactly when its cast to `F` is. -/
theorem cast_eq_zero (n : ℕ) (hn : n < r) : (n : F) = 0 ↔ n = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hn, fun h => h ▸ dvd_zero r⟩

/-- `is_zero x` tests `x = 0` in `F` for `x` below `r`. -/
theorem is_zero_spec (x : U4) (hx : u256 x < r) :
    reference_sumcheck.is_zero x ⦃ b => (b = true ↔ (u256 x : F) = 0) ⦄ := by
  unfold reference_sumcheck.is_zero
  step with Claims.zero_spec as ⟨z, hz⟩
  refine spec_mono (Library.same_spec x z) fun b hb => ?_
  rw [hb, hz, cast_eq_zero _ hx]

end Sumcheck
