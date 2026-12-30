import FieldProof.SumcheckDefs
/-! The closed forms `optNext8`, `optNext9` equal the barycentric formula `naiveNext`. -/
open Aeneas Aeneas.Std field_proof

namespace Sumcheck

/-- A positive natural below `r` has a nonzero cast. -/
theorem natCast_ne_zero {n : ℕ} (h0 : 0 < n) (h : n < r) : (n : F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd h0 hd) (by omega)

/-- Distinct naturals below `r` have a nonzero cast difference. -/
theorem natCast_sub_ne_zero {k j : ℕ} (hk : k < r) (hj : j < r) (h : k ≠ j) :
    (k : F) - j ≠ 0 := by
  rw [sub_ne_zero, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj]
  exact h

/-- Each barycentric denominator over at most `r` points is nonzero. -/
theorem bary_ne_zero {N k : ℕ} (hN : N ≤ r) (hk : k < N) : bary N k ≠ 0 := by
  unfold bary
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_erase, Finset.mem_range] at hj
  exact natCast_sub_ne_zero (by omega) (by omega) (Ne.symm hj.1)

/-- A scaled denominator vanishes exactly when the product of every `u - k` vanishes. -/
theorem exists_bary_zero_iff {N : ℕ} (hN : N ≤ r) (u : F) :
    (∃ k < N, bary N k * (u - k) = 0) ↔ ∏ k ∈ Finset.range N, (u - k) = 0 := by
  rw [Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range, mul_eq_zero]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · exact absurd h (bary_ne_zero hN hk)
    · exact ⟨k, hk, h⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨k, hk, Or.inr h⟩

/-- Off the points, `u - k` is nonzero for every point `k`. -/
theorem sub_ne_zero_of_not_exists {N : ℕ} {u : F} (h : ¬∃ k < N, bary N k * (u - k) = 0) :
    ∀ k < N, u - k ≠ 0 :=
  fun k hk h0 => h ⟨k, hk, by rw [h0, mul_zero]⟩

/-- Off the points, the `naiveNext` value is the sum of `y k / bary N k` times the other
factors. -/
theorem naive_sum_eq {N : ℕ} (y : ℕ → F) (u : F) (hu : ∀ k < N, u - k ≠ 0) :
    (∏ k ∈ Finset.range N, (u - k)) * ∑ k ∈ Finset.range N, y k * (bary N k * (u - k))⁻¹ =
      ∑ k ∈ Finset.range N, y k * (bary N k)⁻¹ * ∏ j ∈ (Finset.range N).erase k, (u - j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.mul_prod_erase _ _ hk, mul_inv]
  calc (u - k) * (∏ j ∈ (Finset.range N).erase k, (u - j)) * (y k * ((bary N k)⁻¹ * (u - k)⁻¹))
      = y k * (bary N k)⁻¹ * (∏ j ∈ (Finset.range N).erase k, (u - j)) *
          ((u - k) * (u - k)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hu k (Finset.mem_range.mp hk)), mul_one]

/-- `b⁻¹ = m * c⁻¹` when `m * b = c` and `c` is nonzero. -/
theorem inv_eq_of_mul {b m c : F} (h : m * b = c) (hc : c ≠ 0) : b⁻¹ = m * c⁻¹ := by
  subst h
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hc), one_mul]

/-- `7!` is nonzero in `F`. -/
theorem f5040_ne_zero : (5040 : F) ≠ 0 := by
  exact_mod_cast natCast_ne_zero (n := 5040) (by norm_num) (by norm_num [r])

/-- `8!` is nonzero in `F`. -/
theorem f40320_ne_zero : (40320 : F) ≠ 0 := by
  exact_mod_cast natCast_ne_zero (n := 40320) (by norm_num) (by norm_num [r])

/-- The inverse barycentric denominators over the points `0..8`, as multiples of `1 / 7!`. -/
theorem bary8_inv :
    (bary 8 0)⁻¹ = -1 * (5040 : F)⁻¹ ∧ (bary 8 1)⁻¹ = 7 * (5040 : F)⁻¹ ∧
    (bary 8 2)⁻¹ = -21 * (5040 : F)⁻¹ ∧ (bary 8 3)⁻¹ = 35 * (5040 : F)⁻¹ ∧
    (bary 8 4)⁻¹ = -35 * (5040 : F)⁻¹ ∧ (bary 8 5)⁻¹ = 21 * (5040 : F)⁻¹ ∧
    (bary 8 6)⁻¹ = -7 * (5040 : F)⁻¹ ∧ (bary 8 7)⁻¹ = 1 * (5040 : F)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine inv_eq_of_mul ?_ f5040_ne_zero
    simp [bary, Finset.range_add_one, Finset.erase_insert_of_ne, Finset.erase_insert_eq_erase]
    norm_num

/-- The product of the eight point factors, grouped as `optNext8` groups it. -/
theorem prod8 (u : F) : ∏ k ∈ Finset.range 8, (u - k) =
    u * (u - 7) * (u * (u - 7) + 6) * ((u * (u - 7) + 10) * (u * (u - 7) + 12)) := by
  simp [Finset.prod_range_succ]
  ring

/-- `optNext8` equals the barycentric formula over the points `0..8`. -/
theorem optNext8_eq (y : ℕ → F) (u : F) : optNext8 y u = naiveNext 8 y u := by
  have hc : (∃ k < 8, bary 8 k * (u - k) = 0) ↔
      (u * (u - 7) * (u * (u - 7) + 6) = 0 ∨ (u * (u - 7) + 10) * (u * (u - 7) + 12) = 0) := by
    rw [exists_bary_zero_iff (by norm_num [r]), prod8]
    exact mul_eq_zero
  unfold optNext8 naiveNext
  simp only []
  by_cases h : u * (u - 7) * (u * (u - 7) + 6) = 0 ∨
      (u * (u - 7) + 10) * (u * (u - 7) + 12) = 0
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
  have hn := mt hc.mp h
  rw [ite_eq_right h, ite_eq_right hn, naive_sum_eq y u (sub_ne_zero_of_not_exists hn)]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := bary8_inv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6,
    h7]
  simp [Finset.range_add_one, Finset.erase_insert_of_ne, Finset.erase_insert_eq_erase, pair7]
  generalize (5040 : F)⁻¹ = i
  ring

/-- The inverse barycentric denominators over the points `0..9`, as multiples of `1 / 8!`. -/
theorem bary9_inv :
    (bary 9 0)⁻¹ = 1 * (40320 : F)⁻¹ ∧ (bary 9 1)⁻¹ = -8 * (40320 : F)⁻¹ ∧
    (bary 9 2)⁻¹ = 28 * (40320 : F)⁻¹ ∧ (bary 9 3)⁻¹ = -56 * (40320 : F)⁻¹ ∧
    (bary 9 4)⁻¹ = 70 * (40320 : F)⁻¹ ∧ (bary 9 5)⁻¹ = -56 * (40320 : F)⁻¹ ∧
    (bary 9 6)⁻¹ = 28 * (40320 : F)⁻¹ ∧ (bary 9 7)⁻¹ = -8 * (40320 : F)⁻¹ ∧
    (bary 9 8)⁻¹ = 1 * (40320 : F)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine inv_eq_of_mul ?_ f40320_ne_zero
    simp [bary, Finset.range_add_one, Finset.erase_insert_of_ne, Finset.erase_insert_eq_erase]
    norm_num

/-- The product of the nine point factors, grouped as `optNext9` groups it. -/
theorem prod9 (u : F) : ∏ k ∈ Finset.range 9, (u - k) =
    (u - 4) * (((u - 4) * (u - 4) + -1) * ((u - 4) * (u - 4) + -4) *
      (((u - 4) * (u - 4) + -9) * ((u - 4) * (u - 4) + -16))) := by
  simp [Finset.prod_range_succ]
  ring

/-- `optNext9` equals the barycentric formula over the points `0..9`. -/
theorem optNext9_eq (y : ℕ → F) (u : F) : optNext9 y u = naiveNext 9 y u := by
  have hc : (∃ k < 9, bary 9 k * (u - k) = 0) ↔
      (u - 4 = 0 ∨ ((u - 4) * (u - 4) + -1) * ((u - 4) * (u - 4) + -4) *
        (((u - 4) * (u - 4) + -9) * ((u - 4) * (u - 4) + -16)) = 0) := by
    rw [exists_bary_zero_iff (by norm_num [r]), prod9]
    exact mul_eq_zero
  unfold optNext9 naiveNext
  simp only []
  by_cases h : u - 4 = 0 ∨ ((u - 4) * (u - 4) + -1) * ((u - 4) * (u - 4) + -4) *
      (((u - 4) * (u - 4) + -9) * ((u - 4) * (u - 4) + -16)) = 0
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
  have hn := mt hc.mp h
  rw [ite_eq_right h, ite_eq_right hn, naive_sum_eq y u (sub_ne_zero_of_not_exists hn)]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := bary9_inv
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3, h4, h5, h6,
    h7, h8]
  simp [Finset.range_add_one, Finset.erase_insert_of_ne, Finset.erase_insert_eq_erase, pair8]
  generalize (40320 : F)⁻¹ = i
  ring

end Sumcheck
