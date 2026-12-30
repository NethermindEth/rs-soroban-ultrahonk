import FieldProof.SumcheckDefs
import FieldProof.Mathlib
/-! The ZK consistency check in the field: develop's identity with inverses (`naiveDiff`), the
inversion-free identity of `ultrahonk_core::consistency` (`optDiff`), and their agreement. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency

open Sumcheck (F)

/-- The generator `g` of the Libra subgroup, as a number. -/
def gN : ℕ := 0x07b0c561a6148404f086204a9f36ffb0617942546750f230c893619174a57a76

/-- `g^-1`, as a number. -/
def giN : ℕ := 0x204bd3277422fad364751ad938e2b5e6a54cf8c68712848a692c553d0329f5d6

/-- `g` in the field. -/
def g : F := gN

/-- `g^-1` in the field. -/
def gi : F := giN

theorem gN_pow : gN ^ 256 % r = 1 := by unfold gN r; norm_num

theorem g_gi_mod : gN * giN % r = 1 := by unfold gN giN r; norm_num

/-- A number whose residue is one is one in the field. -/
theorem cast_one_of_mod {a : ℕ} (h : a % r = 1) : (a : F) = 1 := by
  rw [← ZMod.natCast_mod, h, Nat.cast_one]

theorem g_pow : g ^ 256 = 1 := by
  unfold g; rw [← Nat.cast_pow]; exact cast_one_of_mod gN_pow

theorem g_mul_gi : g * gi = 1 := by
  unfold g gi; rw [← Nat.cast_mul]; exact cast_one_of_mod g_gi_mod

theorem gi_pow_255 : gi ^ 255 = g :=
  calc gi ^ 255 = gi ^ 255 * g ^ 256 := by rw [g_pow, mul_one]
    _ = g * (g * gi) ^ 255 := by ring
    _ = g := by rw [g_mul_gi, one_pow, mul_one]

/-- The denominator `d_i = g^-i x - 1`. -/
def den (x : F) (i : ℕ) : F := gi ^ i * x - 1

/-- Outside the subgroup no denominator is zero: `d_i = 0` gives `x = g^i`, so `x^256 = 1`. -/
theorem den_ne (x : F) (hx : x ^ 256 - 1 ≠ 0) (i : ℕ) : den x i ≠ 0 := by
  intro h
  apply hx
  have e : x = g ^ i := by
    have h1 : gi ^ i * x = 1 := by unfold den at h; linear_combination h
    calc x = (g * gi) ^ i * x := by rw [g_mul_gi, one_pow, one_mul]
      _ = g ^ i * (gi ^ i * x) := by ring
      _ = g ^ i := by rw [h1, mul_one]
  rw [e, ← pow_mul, mul_comm, pow_mul, g_pow, one_pow, sub_self]

theorem den_zero (x : F) : den x 0 = x - 1 := by simp [den]

theorem den_last (x : F) : den x 255 = g * x - 1 := by rw [den, gi_pow_255]

/-- develop's Lagrange coefficient `i`: `1` at `0`, `u_k^j` at `1 + 9k + j` for `k < n`. -/
def lam (u : ℕ → F) (n i : ℕ) : F :=
  if i = 0 then 1 else if i ≤ 9 * n then u ((i - 1) / 9) ^ ((i - 1) % 9) else 0

theorem lam_step (u : ℕ → F) {n k j : ℕ} (hk : k < n) (hj : j < 9) :
    lam u n (9 * k + j + 1) = u k ^ j := by
  unfold lam
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  congr 2 <;> omega

/-- The product of `d_1 .. d_(9n)`. -/
def Dp (x : F) (n : ℕ) : F := ∏ s ∈ Finset.range (9 * n), den x (s + 1)

/-- The sum of `lam_(s+1) / d_(s+1)` over `s < 9n`. -/
def Sp (x : F) (u : ℕ → F) (n : ℕ) : F :=
  ∑ s ∈ Finset.range (9 * n), lam u n (s + 1) * (den x (s + 1))⁻¹

/-- develop's sum over the subgroup equals `1 / d_0` plus the challenge part. -/
theorem sum_split (x : F) (u : ℕ → F) (n : ℕ) (hn : n ≤ 25) :
    ∑ i ∈ Finset.range 256, lam u n i * (den x i)⁻¹ = (den x 0)⁻¹ + Sp x u n := by
  rw [Finset.sum_range_succ', show 255 = 9 * n + (255 - 9 * n) by omega, Finset.sum_range_add]
  have h0 : ∑ t ∈ Finset.range (255 - 9 * n), lam u n (9 * n + t + 1) * (den x (9 * n + t + 1))⁻¹
      = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    unfold lam; rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  rw [h0, Sp]
  simp [lam]
  ring

/-- develop's `diff`, with `C`, `L_first` and `L_last` written out. -/
def naiveDiff (e : ℕ → F) (x : F) (u : ℕ → F) (le : F) (n : ℕ) : F :=
  let z := x ^ 256 - 1
  let num := z * (256 : F)⁻¹
  let C := (∑ i ∈ Finset.range 256, lam u n i * (den x i)⁻¹) * num
  (den x 0)⁻¹ * num * e 2 + (x - gi) * (e 1 - e 2 - e 0 * C)
    + (den x 255)⁻¹ * num * (e 2 - le) - z * e 3

/-- The inversion-free `diff` of `ultrahonk_core::consistency`, from the fraction
`(Dp * Sp, Dp)` that `challenge_sum` returns. -/
def optDiff (e : ℕ → F) (x : F) (u : ℕ → F) (le : F) (n : ℕ) : F :=
  let z := x ^ 256 - 1
  let D := Dp x n
  let N := D * Sp x u n
  let d0 := x - 1
  let dl := g * x - 1
  let cn := N * d0 + D
  let cd := D * d0
  z * (e 2 * (D * dl) + (e 2 - le) * cd)
    + ((x - gi) * (256 * ((e 1 - e 2) * cd) - e 0 * (z * cn)) - 256 * (z * (e 3 * cd))) * dl

theorem f256_ne : (256 : F) ≠ 0 := by
  have : ((256 : ℕ) : F) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; unfold r; norm_num
  simpa using this

theorem Dp_ne (x : F) (hx : x ^ 256 - 1 ≠ 0) (n : ℕ) : Dp x n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun s _ => den_ne x hx (s + 1)

/-- The optimised identity is develop's times `256 * D * d_0 * d_255`. -/
theorem optDiff_eq (e : ℕ → F) (x : F) (u : ℕ → F) (le : F) (n : ℕ) (hn : n ≤ 25)
    (hx : x ^ 256 - 1 ≠ 0) :
    optDiff e x u le n = 256 * (Dp x n * (x - 1)) * (g * x - 1) * naiveDiff e x u le n := by
  have h0 : x - 1 ≠ 0 := by rw [← den_zero]; exact den_ne x hx 0
  have hl : g * x - 1 ≠ 0 := by rw [← den_last]; exact den_ne x hx 255
  have hP : (256 : F) * (256 : F)⁻¹ = 1 := mul_inv_cancel₀ f256_ne
  have hQ : (x - 1) * (x - 1)⁻¹ = 1 := mul_inv_cancel₀ h0
  have hW : (g * x - 1) * (g * x - 1)⁻¹ = 1 := mul_inv_cancel₀ hl
  unfold optDiff naiveDiff
  simp only
  rw [sum_split x u n hn, den_zero, den_last]
  set D := Dp x n
  set S := Sp x u n
  set z := x ^ 256 - 1
  linear_combination
    (-(D * (g * x - 1) * z * e 2 * ((x - 1) * (x - 1)⁻¹)
      - (x - gi) * e 0 * z * (g * x - 1) * D * ((x - 1) * (x - 1)⁻¹ + (x - 1) * S)
      + D * (x - 1) * z * (e 2 - le) * ((g * x - 1) * (g * x - 1)⁻¹))) * hP
    + (-(D * (g * x - 1) * z * e 2 - (x - gi) * e 0 * z * (g * x - 1) * D)) * hQ
    + (-(D * (x - 1) * z * (e 2 - le))) * hW

theorem optDiff_eq_zero_iff (e : ℕ → F) (x : F) (u : ℕ → F) (le : F) (n : ℕ) (hn : n ≤ 25)
    (hx : x ^ 256 - 1 ≠ 0) : optDiff e x u le n = 0 ↔ naiveDiff e x u le n = 0 := by
  have h0 : x - 1 ≠ 0 := by rw [← den_zero]; exact den_ne x hx 0
  have hl : g * x - 1 ≠ 0 := by rw [← den_last]; exact den_ne x hx 255
  rw [optDiff_eq e x u le n hn hx]
  have hD := Dp_ne x hx n
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exfalso
      simp only [mul_eq_zero] at h
      rcases h with ((h | h | h) | h) <;> simp_all [f256_ne]
    · exact h
  · intro h; rw [h, mul_zero]

end Consistency
