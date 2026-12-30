import FieldProof.Mathlib
import FieldProof.Defs
/-! Specs of the helpers that the unrolled products of `ultrahonk_core.field.mont.rs` call, and a stepping tactic. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Products

theorem size64 : U64.size = 2^64 := by
  simp [U64.size, U64.numBits]

theorem wmul_val (x y : U64) : (core.num.U64.wrapping_mul x y).val = x.val * y.val % 2^64 := by
  rw [core.num.U64.wrapping_mul_val_eq]; simp [size64]

theorem wadd_val (x y : U64) : (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2^64 := by
  rw [core.num.U64.wrapping_add_val_eq]; simp [size64]

@[step] theorem mask_spec : ultrahonk_core.field.mont.MASK ⦃ m => m.val = 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.MASK ultrahonk_core.field.mont.MASK32 ultrahonk_core.field.mont.W
  step*

@[step] theorem M0_spec : ultrahonk_core.field.mont.M0 ⦃ m => m.val = 268435457 ⦄ := by
  unfold ultrahonk_core.field.mont.M0 ultrahonk_core.field.mont.MODULUS
  step*

theorem reduce_spec (t : U64) {X B : ℕ} (h : t.val = X % 2^64) (hX : X ≤ B)
    (hB : B + (2^29-1)*268435457 < 2^64) :
    ultrahonk_core.field.mont.reduce_column t ⦃ q c => q.val ≤ 2^29-1 ∧ c.val = c.val % 2^64 ∧ c.val ≤ 2^35 ∧
      c.val * 2^29 = X + q.val * 268435457 ⦄ := by
  unfold ultrahonk_core.field.mont.reduce_column ultrahonk_core.field.mont.mac
  step*
  all_goals try (simp [ultrahonk_core.field.mont.W]; done)
  have hW : ultrahonk_core.field.mont.W.val = 29 := by simp [ultrahonk_core.field.mont.W]
  have hX64 : X < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hX64] at h
  have hq : q.val = X * 268435455 % 2^29 := by
    rw [q_post, UScalar.val_and, i1_post, Nat.and_two_pow_sub_one_eq_mod, i_post, wmul_val, h]
    rw [Nat.mod_mod_of_dvd _ (by norm_num)]; simp [ultrahonk_core.field.mont.INV]
  have hq29 : q.val < 2^29 := by rw [hq]; exact Nat.mod_lt _ (by norm_num)
  have hx : x.val = q.val * 268435457 := by
    rw [x_post, wmul_val, i2_post]; exact Nat.mod_eq_of_lt (by omega)
  have hs : (core.num.U64.wrapping_add t x).val = X + q.val * 268435457 := by
    rw [wadd_val, h, hx]; exact Nat.mod_eq_of_lt (by omega)
  have hd : (X + q.val * 268435457) % 2^29 = 0 := by rw [hq]; omega
  rw [hs, hW, Nat.shiftRight_eq_div_pow] at i4_post
  refine ⟨by omega, (Nat.mod_eq_of_lt (by scalar_tac)).symm, by omega, by omega⟩

theorem split_spec (t : U64) {X B : ℕ} (h : t.val = X % 2^64) (hX : X ≤ B) (hB : B < 2^64) :
    ultrahonk_core.field.mont.split t ⦃ o c => o.val ≤ 2^29-1 ∧ c.val = c.val % 2^64 ∧ c.val ≤ 2^35 ∧
      o.val + c.val * 2^29 = X ⦄ := by
  unfold ultrahonk_core.field.mont.split
  step*
  all_goals try (simp [ultrahonk_core.field.mont.W]; done)
  have hW : ultrahonk_core.field.mont.W.val = 29 := by simp [ultrahonk_core.field.mont.W]
  rw [Nat.mod_eq_of_lt (by omega : X < 2^64)] at h
  rw [hW, Nat.shiftRight_eq_div_pow, h] at i3_post
  have ho : i2.val = X % 2^29 := by
    rw [i2_post, UScalar.cast_val_eq, i1_post, UScalar.val_and, i_post,
      Nat.and_two_pow_sub_one_eq_mod, h]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))
  refine ⟨by omega, (Nat.mod_eq_of_lt (by scalar_tac)).symm, by omega, by omega⟩

theorem mac_acc {acc x y : U64} {X B Bx By : ℕ} (h : acc.val = X % 2^64) (hX : X ≤ B)
    (hx : x.val ≤ Bx) (hy : y.val ≤ By) :
    ultrahonk_core.field.mont.mac acc x y ⦃ z => z.val = (X + x.val * y.val) % 2^64 ∧
      X + x.val * y.val ≤ B + Bx * By ⦄ := by
  unfold ultrahonk_core.field.mont.mac
  simp only [lift, bind_ok, spec_ok]
  refine ⟨?_, Nat.add_le_add hX (Nat.mul_le_mul hx hy)⟩
  rw [wadd_val, wmul_val, h]
  simp [Nat.add_mod]

theorem wmul_spec {x y : U64} {Bx By : ℕ} (hx : x.val ≤ Bx) (hy : y.val ≤ By) :
    lift (core.num.U64.wrapping_mul x y) ⦃ z => z.val = (x.val * y.val) % 2^64 ∧
      x.val * y.val ≤ Bx * By ⦄ := by
  simp only [lift, spec_ok]
  exact ⟨wmul_val x y, Nat.mul_le_mul hx hy⟩

theorem wadd_spec {x y : U64} {X B By : ℕ} (h : x.val = X % 2^64) (hX : X ≤ B)
    (hy : y.val ≤ By) :
    lift (core.num.U64.wrapping_add x y) ⦃ z => z.val = (X + y.val) % 2^64 ∧
      X + y.val ≤ B + By ⦄ := by
  simp only [lift, spec_ok]
  refine ⟨?_, Nat.add_le_add hX hy⟩
  rw [wadd_val, h]; simp [Nat.add_mod]

theorem cast32_spec (x : U64) :
    lift (UScalar.cast .U32 x) ⦃ z => z.val = x.val % 2^32 ⦄ := by
  simp only [lift, spec_ok]; simp

theorem shl1_spec (x : U64) {Bx : ℕ} (hx : x.val ≤ Bx) (hB : 2 * Bx < 2^64) :
    x <<< 1#i32 ⦃ z => z.val = 2 * x.val ∧ z.val ≤ 2 * Bx ⦄ := by
  step*
  rw [Nat.shiftLeft_eq, size64, Nat.mod_eq_of_lt (by omega)] at z_post
  constructor <;> omega

/-- Widened limbs: limb `j` of `a` in a `u64`. -/
theorem widen_spec (a : Array U32 9#usize) {B : ℕ} (hB : ∀ j < 9, limb a j ≤ B) :
    ultrahonk_core.field.mont.widen a ⦃ w => ∀ j < 9, (w.val[j]!).val = limb a j ∧ limb a j ≤ B ⦄ := by
  unfold ultrahonk_core.field.mont.widen
  step*
  intro j hj
  refine ⟨?_, hB j hj⟩
  interval_cases j <;> simp_all [limb, getElem!_pos]

theorem idx_spec {n : Usize} (w : Array U64 n) (k : ℕ) (hk : k ≤ UScalar.cMax .Usize)
    {f : ℕ → ℕ} {B : ℕ} (hw : ∀ j < n.val, (w.val[j]!).val = f j ∧ f j ≤ B) (hkn : k < n.val) :
    Array.index_usize w (Usize.ofNat k hk) ⦃ x => x.val = f k ∧ x.val ≤ B ∧
      x.val = x.val % 2^64 ⦄ := by
  step*
  have h := hw k hkn
  rw [getElem!_pos w.val k (by scalar_tac), ← x_post] at h
  exact ⟨h.1, h.1 ▸ h.2, (Nat.mod_eq_of_lt (by scalar_tac)).symm⟩

@[step] theorem M1_spec : ultrahonk_core.field.mont.M1 ⦃ m => m.val = 521120927 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M1 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M2_spec : ultrahonk_core.field.mont.M2 ⦃ m => m.val = 240919632 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M2 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M3_spec : ultrahonk_core.field.mont.M3 ⦃ m => m.val = 131109107 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M3 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M4_spec : ultrahonk_core.field.mont.M4 ⦃ m => m.val = 361091715 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M4 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M5_spec : ultrahonk_core.field.mont.M5 ⦃ m => m.val = 47923392 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M5 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M6_spec : ultrahonk_core.field.mont.M6 ⦃ m => m.val = 10936641 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M6 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M7_spec : ultrahonk_core.field.mont.M7 ⦃ m => m.val = 240920116 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M7 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

@[step] theorem M8_spec : ultrahonk_core.field.mont.M8 ⦃ m => m.val = 3171406 ∧ m.val ≤ 2^29 - 1 ⦄ := by
  unfold ultrahonk_core.field.mont.M8 ultrahonk_core.field.mont.MODULUS
  step*
  simp_all [Array.make]

/-- Column `k` of a wide accumulator. -/
def col (s : Array U64 18#usize) (k : ℕ) : ℕ := (s.val[k]!).val

/-- The number that 18 uncarried columns hold: column `k` has weight `2^(29k)`. -/
def wide (s : Array U64 18#usize) : ℕ := ∑ k ∈ Finset.range 18, col s k * 2^(29*k)

theorem wide_eq (s : Array U64 18#usize) : wide s = col s 0 + col s 1 * 2^29 + col s 2 * 2^58 + col s 3 * 2^87 + col s 4 * 2^116 + col s 5 * 2^145 + col s 6 * 2^174 + col s 7 * 2^203 + col s 8 * 2^232 + col s 9 * 2^261 + col s 10 * 2^290 + col s 11 * 2^319 + col s 12 * 2^348 + col s 13 * 2^377 + col s 14 * 2^406 + col s 15 * 2^435 + col s 16 * 2^464 + col s 17 * 2^493 := by
  simp [wide, Finset.sum_range_succ]

theorem col_idx (s : Array U64 18#usize) {B : ℕ} (hs : ∀ k < 18, col s k ≤ B) :
    ∀ k < (18#usize).val, (s.val[k]!).val = col s k ∧ col s k ≤ B :=
  fun k hk => ⟨rfl, hs k (by simpa using hk)⟩

theorem col_make (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 : U64) (h) :
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 0 = x0.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 1 = x1.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 2 = x2.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 3 = x3.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 4 = x4.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 5 = x5.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 6 = x6.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 7 = x7.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 8 = x8.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 9 = x9.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 10 = x10.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 11 = x11.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 12 = x12.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 13 = x13.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 14 = x14.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 15 = x15.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 16 = x16.val ∧
    col (Array.make 18#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] h) 17 = x17.val := by
  simp [col, Array.make]

theorem bnd_le (Bs n P : ℕ) (h : n ≤ 9) : Bs + n * P ≤ Bs + 9 * P :=
  Nat.add_le_add_left (Nat.mul_le_mul_right P h) Bs

theorem r_eq : r = 268435457 + 521120927 * 2^29 + 240919632 * 2^58 + 131109107 * 2^87
    + 361091715 * 2^116 + 47923392 * 2^145 + 10936641 * 2^174 + 240920116 * 2^203
    + 3171406 * 2^232 := by
  unfold r; norm_num

theorem value_eq (a : Array U32 9#usize) : value a = limb a 0 + limb a 1 * 2^29 + limb a 2 * 2^58
    + limb a 3 * 2^87 + limb a 4 * 2^116 + limb a 5 * 2^145 + limb a 6 * 2^174
    + limb a 7 * 2^203 + limb a 8 * 2^232 := by
  simp [value, valN, Finset.sum_range_succ]

theorem limb_make (x0 x1 x2 x3 x4 x5 x6 x7 x8 : U32) (h) :
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 0 = x0.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 1 = x1.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 2 = x2.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 3 = x3.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 4 = x4.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 5 = x5.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 6 = x6.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 7 = x7.val ∧
    limb (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) 8 = x8.val := by
  simp [limb, Array.make]

/-- The output of a Montgomery reduction: eight 29-bit limbs and a top limb, whose value
satisfies `V * 2^261 = S + Q * r`. -/
theorem out_spec (o0 o1 o2 o3 o4 o5 o6 o7 t : U32) (top Q S : ℕ) (h9)
    (h0 : o0.val ≤ 2^29-1) (h1 : o1.val ≤ 2^29-1) (h2 : o2.val ≤ 2^29-1) (h3 : o3.val ≤ 2^29-1)
    (h4 : o4.val ≤ 2^29-1) (h5 : o5.val ≤ 2^29-1) (h6 : o6.val ≤ 2^29-1) (h7 : o7.val ≤ 2^29-1)
    (ht : t.val = top % 2^32)
    (tot : (o0.val + o1.val * 2^29 + o2.val * 2^58 + o3.val * 2^87 + o4.val * 2^116
      + o5.val * 2^145 + o6.val * 2^174 + o7.val * 2^203 + top * 2^232) * 2^261 = S + Q * r)
    (hQ : Q < 2^261) (hS : S < r * 2^261) :
    Valid (Array.make 9#usize [o0, o1, o2, o3, o4, o5, o6, o7, t] h9) ∧
      value (Array.make 9#usize [o0, o1, o2, o3, o4, o5, o6, o7, t] h9) * 2^261 ≡ S [MOD r] := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := limb_make o0 o1 o2 o3 o4 o5 o6 o7 t h9
  generalize hV : o0.val + o1.val * 2^29 + o2.val * 2^58 + o3.val * 2^87 + o4.val * 2^116
      + o5.val * 2^145 + o6.val * 2^174 + o7.val * 2^203 + top * 2^232 = V at tot
  have hQr : Q * r ≤ (2^261 - 1) * r := Nat.mul_le_mul_right r (by omega)
  have hlt : V * 2^261 < 2 * r * 2^261 := by
    rw [tot]; unfold r at hS hQr ⊢; omega
  have hV2 : V < 2 * r := Nat.lt_of_mul_lt_mul_right hlt
  have htop : top < 2^23 := by unfold r at hV2; omega
  have ht' : t.val = top := by rw [ht]; exact Nat.mod_eq_of_lt (by omega)
  have hval : value (Array.make 9#usize [o0, o1, o2, o3, o4, o5, o6, o7, t] h9) = V := by
    rw [value_eq, l0, l1, l2, l3, l4, l5, l6, l7, l8, ht', ← hV]
  refine ⟨⟨?_, by rw [hval]; exact hV2⟩, ?_⟩
  · intro j hj
    interval_cases j <;> simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, ht'] <;> omega
  · rw [hval, tot]; unfold Nat.ModEq; exact Nat.add_mul_mod_self_right _ _ _

theorem q_lt {q0 q1 q2 q3 q4 q5 q6 q7 q8 : U64}
    (h0 : q0.val ≤ 2^29-1) (h1 : q1.val ≤ 2^29-1) (h2 : q2.val ≤ 2^29-1) (h3 : q3.val ≤ 2^29-1)
    (h4 : q4.val ≤ 2^29-1) (h5 : q5.val ≤ 2^29-1) (h6 : q6.val ≤ 2^29-1) (h7 : q7.val ≤ 2^29-1)
    (h8 : q8.val ≤ 2^29-1) :
    q0.val + q1.val * 2^29 + q2.val * 2^58 + q3.val * 2^87 + q4.val * 2^116 + q5.val * 2^145
      + q6.val * 2^174 + q7.val * 2^203 + q8.val * 2^232 < 2^261 := by
  omega

/-- The column equations of a Montgomery reduction add up to `V * 2^261 = S + Q * r`. -/
theorem redc_identity (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 q0 q1 q2 q3 q4 q5 q6 q7 q8 o0 o1 o2 o3 o4 o5 o6 o7 S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 S16 : ℤ)
        (e0 : c0 * 2^29 = S0 + q0 * 268435457)
    (e1 : c1 * 2^29 = c0 + S1 + q0 * 521120927 + q1 * 268435457)
    (e2 : c2 * 2^29 = c1 + S2 + q0 * 240919632 + q1 * 521120927 + q2 * 268435457)
    (e3 : c3 * 2^29 = c2 + S3 + q0 * 131109107 + q1 * 240919632 + q2 * 521120927 + q3 * 268435457)
    (e4 : c4 * 2^29 = c3 + S4 + q0 * 361091715 + q1 * 131109107 + q2 * 240919632 + q3 * 521120927 + q4 * 268435457)
    (e5 : c5 * 2^29 = c4 + S5 + q0 * 47923392 + q1 * 361091715 + q2 * 131109107 + q3 * 240919632 + q4 * 521120927 + q5 * 268435457)
    (e6 : c6 * 2^29 = c5 + S6 + q0 * 10936641 + q1 * 47923392 + q2 * 361091715 + q3 * 131109107 + q4 * 240919632 + q5 * 521120927 + q6 * 268435457)
    (e7 : c7 * 2^29 = c6 + S7 + q0 * 240920116 + q1 * 10936641 + q2 * 47923392 + q3 * 361091715 + q4 * 131109107 + q5 * 240919632 + q6 * 521120927 + q7 * 268435457)
    (e8 : c8 * 2^29 = c7 + S8 + q0 * 3171406 + q1 * 240920116 + q2 * 10936641 + q3 * 47923392 + q4 * 361091715 + q5 * 131109107 + q6 * 240919632 + q7 * 521120927 + q8 * 268435457)
    (e9 : o0 + c9 * 2^29 = c8 + S9 + q1 * 3171406 + q2 * 240920116 + q3 * 10936641 + q4 * 47923392 + q5 * 361091715 + q6 * 131109107 + q7 * 240919632 + q8 * 521120927)
    (e10 : o1 + c10 * 2^29 = c9 + S10 + q2 * 3171406 + q3 * 240920116 + q4 * 10936641 + q5 * 47923392 + q6 * 361091715 + q7 * 131109107 + q8 * 240919632)
    (e11 : o2 + c11 * 2^29 = c10 + S11 + q3 * 3171406 + q4 * 240920116 + q5 * 10936641 + q6 * 47923392 + q7 * 361091715 + q8 * 131109107)
    (e12 : o3 + c12 * 2^29 = c11 + S12 + q4 * 3171406 + q5 * 240920116 + q6 * 10936641 + q7 * 47923392 + q8 * 361091715)
    (e13 : o4 + c13 * 2^29 = c12 + S13 + q5 * 3171406 + q6 * 240920116 + q7 * 10936641 + q8 * 47923392)
    (e14 : o5 + c14 * 2^29 = c13 + S14 + q6 * 3171406 + q7 * 240920116 + q8 * 10936641)
    (e15 : o6 + c15 * 2^29 = c14 + S15 + q7 * 3171406 + q8 * 240920116)
    (e16 : o7 + c16 * 2^29 = c15 + S16 + q8 * 3171406) :
    (o0 + o1 * 2^29 + o2 * 2^58 + o3 * 2^87 + o4 * 2^116 + o5 * 2^145 + o6 * 2^174 + o7 * 2^203 + c16 * 2^232) * 2^261 = (S0 + S1 * 2^29 + S2 * 2^58 + S3 * 2^87 + S4 * 2^116 + S5 * 2^145 + S6 * 2^174 + S7 * 2^203 + S8 * 2^232 + S9 * 2^261 + S10 * 2^290 + S11 * 2^319 + S12 * 2^348 + S13 * 2^377 + S14 * 2^406 + S15 * 2^435 + S16 * 2^464) + (q0 + q1 * 2^29 + q2 * 2^58 + q3 * 2^87 + q4 * 2^116 + q5 * 2^145 + q6 * 2^174 + q7 * 2^203 + q8 * 2^232) * (r : ℤ) := by
  rw [r_eq]; push_cast
  linear_combination e0 + 2^29 * e1 + 2^58 * e2 + 2^87 * e3 + 2^116 * e4 + 2^145 * e5 + 2^174 * e6 + 2^203 * e7 + 2^232 * e8 + 2^261 * e9 + 2^290 * e10 + 2^319 * e11 + 2^348 * e12 + 2^377 * e13 + 2^406 * e14 + 2^435 * e15 + 2^464 * e16

theorem is_modulus_make (x0 x1 x2 x3 x4 x5 x6 x7 x8 : U32) (h) :
    ultrahonk_core.field.mont.is_modulus (Array.make 9#usize [x0, x1, x2, x3, x4, x5, x6, x7, x8] h) ⦃ b =>
      (b = true ↔ (x0.val = 268435457 ∧ x1.val = 521120927 ∧ x2.val = 240919632 ∧
        x3.val = 131109107 ∧ x4.val = 361091715 ∧ x5.val = 47923392 ∧ x6.val = 10936641 ∧
        x7.val = 240920116 ∧ x8.val = 3171406)) ⦄ := by
  unfold ultrahonk_core.field.mont.is_modulus ultrahonk_core.field.mont.MODULUS
  step*
  all_goals simp only [Array.make] at *
  all_goals subst_vars
  all_goals simp_all [UScalar.eq_equiv]

theorem value_zero : value ultrahonk_core.field.mont.ZERO = 0 := by
  simp [value, valN, limb, ultrahonk_core.field.mont.ZERO, Finset.sum_range_succ]

theorem limbs29_zero : Limbs29 ultrahonk_core.field.mont.ZERO := by
  intro j hj; interval_cases j <;> simp [limb, ultrahonk_core.field.mont.ZERO]

/-- The end of `from_mont`: the result below `2r` and at most `r`, and `r` maps to zero. -/
theorem from_out (o0 o1 o2 o3 o4 o5 o6 o7 t : U32) (top Q S : ℕ) (h9)
    (h0 : o0.val ≤ 2^29-1) (h1 : o1.val ≤ 2^29-1) (h2 : o2.val ≤ 2^29-1) (h3 : o3.val ≤ 2^29-1)
    (h4 : o4.val ≤ 2^29-1) (h5 : o5.val ≤ 2^29-1) (h6 : o6.val ≤ 2^29-1) (h7 : o7.val ≤ 2^29-1)
    (ht : t.val = top % 2^32)
    (tot : (o0.val + o1.val * 2^29 + o2.val * 2^58 + o3.val * 2^87 + o4.val * 2^116
      + o5.val * 2^145 + o6.val * 2^174 + o7.val * 2^203 + top * 2^232) * 2^261 = S + Q * r)
    (hQ : Q < 2^261) (hS : S < 2 * r) :
    (do
      let b ← ultrahonk_core.field.mont.is_modulus (Array.make 9#usize [o0, o1, o2, o3, o4, o5, o6, o7, t] h9)
      if b then ok ultrahonk_core.field.mont.ZERO else ok (Array.make 9#usize [o0, o1, o2, o3, o4, o5, o6, o7, t] h9))
      ⦃ c => Limbs29 c ∧ value c < r ∧ value c * 2^261 ≡ S [MOD r] ⦄ := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8⟩ := limb_make o0 o1 o2 o3 o4 o5 o6 o7 t h9
  generalize hV : o0.val + o1.val * 2^29 + o2.val * 2^58 + o3.val * 2^87 + o4.val * 2^116
      + o5.val * 2^145 + o6.val * 2^174 + o7.val * 2^203 + top * 2^232 = V at tot
  have hQr : Q * r ≤ (2^261 - 1) * r := Nat.mul_le_mul_right r (by omega)
  have hlt : V * 2^261 < (r + 1) * 2^261 := by
    rw [tot]; unfold r at hS hQr ⊢; omega
  have hVr : V ≤ r := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hlt)
  have htop : top < 2^23 := by unfold r at hVr; omega
  have ht' : t.val = top := by rw [ht]; exact Nat.mod_eq_of_lt (by omega)
  have hval : value (Array.make 9#usize [o0, o1, o2, o3, o4, o5, o6, o7, t] h9) = V := by
    rw [value_eq, l0, l1, l2, l3, l4, l5, l6, l7, l8, ht', ← hV]
  apply spec_bind (is_modulus_make o0 o1 o2 o3 o4 o5 o6 o7 t h9)
  intro b hb
  cases b
  · simp only [Bool.false_eq_true, false_iff] at hb
    simp only [Bool.false_eq_true, ↓reduceIte, spec_ok]
    have hne : V ≠ r := by
      intro e; apply hb; rw [ht']; unfold r at e; omega
    refine ⟨?_, by rw [hval]; omega, ?_⟩
    · intro j hj
      interval_cases j <;> simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, ht'] <;> omega
    · rw [hval, tot]; unfold Nat.ModEq; exact Nat.add_mul_mod_self_right _ _ _
  · simp only [true_iff] at hb
    simp only [↓reduceIte, spec_ok]
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb
    have e : V = r := by
      rw [← hV, ← ht', b0, b1, b2, b3, b4, b5, b6, b7, b8]; unfold r; norm_num
    refine ⟨limbs29_zero, by rw [value_zero]; unfold r; norm_num, ?_⟩
    rw [value_zero, zero_mul]
    have h := congrArg (· % r) tot
    simp only [e, Nat.mul_mod_right, Nat.add_mul_mod_self_right] at h
    exact h

end Products
