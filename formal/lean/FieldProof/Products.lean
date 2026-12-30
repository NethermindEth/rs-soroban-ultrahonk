import FieldProof.ProductsMulSD
import FieldProof.ProductsMulDS
import FieldProof.ProductsSqr
import FieldProof.ProductsMulAdd
import FieldProof.ProductsRedc
import FieldProof.ProductsFromMont
import FieldProof.ProductsAcc
/-! The products of `ultrahonk_core.field.mont.rs` on the operand classes of its header, and its constants. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Products

/-! ## Constants -/

theorem limbs_const (x0 x1 x2 x3 x4 x5 x6 x7 x8 : U32) (h)
    (b : x0.val < 2^29 ∧ x1.val < 2^29 ∧ x2.val < 2^29 ∧ x3.val < 2^29 ∧ x4.val < 2^29 ∧
      x5.val < 2^29 ∧ x6.val < 2^29 ∧ x7.val < 2^29 ∧ x8.val < 2^29) :
    Limbs29 (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := limb_make x0 x1 x2 x3 x4 x5 x6 x7 x8 h
  intro j hj
  interval_cases j <;> simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8] <;> simp_all

theorem value_const (x0 x1 x2 x3 x4 x5 x6 x7 x8 : U32) (h) :
    value (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) = x0.val + x1.val * 2^29
      + x2.val * 2^58 + x3.val * 2^87 + x4.val * 2^116 + x5.val * 2^145 + x6.val * 2^174
      + x7.val * 2^203 + x8.val * 2^232 := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := limb_make x0 x1 x2 x3 x4 x5 x6 x7 x8 h
  rw [value_eq, l0, l1, l2, l3, l4, l5, l6, l7, l8]

/-- `R` is `2^261 mod r`, the Montgomery form of one. -/
theorem value_R : value ultrahonk_core.field.mont.R = 2^261 % r := by
  unfold ultrahonk_core.field.mont.R; rw [value_const]; unfold r; norm_num

/-- `R2` is `2^522 mod r`. -/
theorem value_R2 : value ultrahonk_core.field.mont.R2 = 2^522 % r := by
  unfold ultrahonk_core.field.mont.R2; rw [value_const]; unfold r; norm_num

theorem limbs29_R : Limbs29 ultrahonk_core.field.mont.R := by
  unfold ultrahonk_core.field.mont.R; exact limbs_const _ _ _ _ _ _ _ _ _ _ (by simp)

theorem limbs29_R2 : Limbs29 ultrahonk_core.field.mont.R2 := by
  unfold ultrahonk_core.field.mont.R2; exact limbs_const _ _ _ _ _ _ _ _ _ _ (by simp)

/-! ## Products -/

theorem r_sq_bound (k : ℕ) (hk : k ≤ 168) (x : ℕ) (hx : x ≤ k * r^2) : x < r * 2^261 := by
  have : k * r^2 ≤ 168 * r^2 := Nat.mul_le_mul_right _ hk
  have h : 168 * r^2 < r * 2^261 := by unfold r; norm_num
  omega

theorem le_of_lt' {x n : ℕ} (h : x < n) : x ≤ n - 1 := by omega

/-- `mont_mul` of a sum or reduced `a` and a difference or reduced `b`. -/
theorem mont_mul_sum_diff (a b : Array U32 9#usize) (ha : ∀ j < 9, limb a j < 2^30)
    (hb : ∀ j < 9, limb b j < 3 * 2^29) (hab : value a * value b ≤ 24 * r^2) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ value c * 2^261 ≡ value a * value b [MOD r] ⦄ := by
  unfold ultrahonk_core.field.mont.mont_mul
  exact mont_mul_inline_sum_diff a b (fun j hj => le_of_lt' (ha j hj))
    (fun j hj => le_of_lt' (hb j hj)) (r_sq_bound 24 (by norm_num) _ hab)

/-- `mont_mul` of a difference or reduced `a` and a sum or reduced `b`. -/
theorem mont_mul_diff_sum (a b : Array U32 9#usize) (ha : ∀ j < 9, limb a j < 3 * 2^29)
    (hb : ∀ j < 9, limb b j < 2^30) (hab : value a * value b ≤ 24 * r^2) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ value c * 2^261 ≡ value a * value b [MOD r] ⦄ := by
  unfold ultrahonk_core.field.mont.mont_mul
  exact mont_mul_inline_diff_sum a b (fun j hj => le_of_lt' (ha j hj))
    (fun j hj => le_of_lt' (hb j hj)) (r_sq_bound 24 (by norm_num) _ hab)

theorem valid_mul_le {a b : Array U32 9#usize} (ha : Valid a) (hb : Valid b) :
    value a * value b ≤ 24 * r^2 := by
  have := Nat.mul_le_mul ha.2.le hb.2.le
  nlinarith

/-- `mont_mul` of two reduced operands. -/
theorem mont_mul_spec (a b : Array U32 9#usize) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ value c * 2^261 ≡ value a * value b [MOD r] ⦄ :=
  mont_mul_sum_diff a b (fun j hj => by have := ha.1 j hj; omega)
    (fun j hj => by have := hb.1 j hj; omega) (valid_mul_le ha hb)

/-- `mont_sqr` of a sum or reduced `a`: limbs below `2^30`, value below `4r`. -/
theorem mont_sqr_sum (a : Array U32 9#usize) (ha : ∀ j < 9, limb a j < 2^30)
    (hv : value a < 4 * r) :
    ultrahonk_core.field.mont.mont_sqr a ⦃ c => Valid c ∧ value c * 2^261 ≡ value a * value a [MOD r] ⦄ := by
  refine mont_sqr_spec a (fun j hj => le_of_lt' (ha j hj)) (r_sq_bound 16 (by norm_num) _ ?_)
  have := Nat.mul_le_mul hv.le hv.le
  nlinarith

theorem mont_sqr_valid (a : Array U32 9#usize) (ha : Valid a) :
    ultrahonk_core.field.mont.mont_sqr a ⦃ c => Valid c ∧ value c * 2^261 ≡ value a * value a [MOD r] ⦄ :=
  mont_sqr_sum a (fun j hj => by have := ha.1 j hj; omega) (by have := ha.2; omega)

/-- `mont_mul_add` under the contract of `ultrahonk_core.field.mont.rs`: `a`, `c` reduced or `scale` results (limbs
below `2^29`), `b`, `d` reduced, sums or differences (limbs below `3 * 2^29`), and
`a * b + c * d ≤ 168 r^2`. -/
theorem mont_mul_add_contract (a b c d : Array U32 9#usize) (ha : Limbs29 a)
    (hb : ∀ j < 9, limb b j < 3 * 2^29) (hc : Limbs29 c) (hd : ∀ j < 9, limb d j < 3 * 2^29)
    (hS : value a * value b + value c * value d ≤ 168 * r^2) :
    ultrahonk_core.field.mont.mont_mul_add a b c d ⦃ e => Valid e ∧
      value e * 2^261 ≡ value a * value b + value c * value d [MOD r] ⦄ :=
  mont_mul_add_spec a b c d (fun j hj => le_of_lt' (ha j hj)) (fun j hj => le_of_lt' (hb j hj))
    (fun j hj => le_of_lt' (hc j hj)) (fun j hj => le_of_lt' (hd j hj))
    (r_sq_bound 168 le_rfl _ hS)

theorem coprime_r : Nat.Coprime r (2^261) :=
  Nat.Coprime.pow_right 261 (by unfold r; norm_num)

/-- `to_mont`: limbs below `2^29` and any value below `2^256` into Montgomery form. -/
theorem to_mont_spec (a : Array U32 9#usize) (ha : Limbs29 a) (hv : value a < 2^256) :
    ultrahonk_core.field.mont.to_mont a ⦃ c => Valid c ∧ value c ≡ value a * 2^261 [MOD r] ⦄ := by
  unfold ultrahonk_core.field.mont.to_mont
  have hR2 : value ultrahonk_core.field.mont.R2 < r := by rw [value_R2]; exact Nat.mod_lt _ (by unfold r; norm_num)
  have hab : value a * value ultrahonk_core.field.mont.R2 ≤ 24 * r^2 := by
    have h1 := Nat.mul_le_mul hv.le hR2.le
    have h2 : 2^256 * r ≤ 24 * r^2 := by unfold r; norm_num
    omega
  apply spec_mono (mont_mul_sum_diff a ultrahonk_core.field.mont.R2 (fun j hj => by have := ha j hj; omega)
    (fun j hj => by have := limbs29_R2 j hj; omega) hab)
  rintro c ⟨hc, e⟩
  refine ⟨hc, ?_⟩
  rw [value_R2] at e
  have e2 : value c * 2^261 ≡ value a * 2^261 * 2^261 [MOD r] := by
    refine e.trans ?_
    have := (Nat.mod_modEq (2^522) r).mul_left (value a)
    rw [show value a * 2^261 * 2^261 = value a * 2^522 by ring]
    exact this
  exact Nat.ModEq.cancel_right_of_coprime coprime_r e2

end Products
