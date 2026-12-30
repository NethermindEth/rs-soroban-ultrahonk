import FieldProof.CarryArith
/-! Field equality, the zero test and the small-factor scaling of the field kernel. -/
set_option linter.all false
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Carry

theorem xor_eq_zero (x y : ℕ) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simpa [Nat.xor_assoc] using this
  · intro h; subst h; exact Nat.xor_self x

theorem value_eq_iff (a b : Array U32 9#usize) (ha : Limbs29 a) (hb : Limbs29 b) :
    value a = value b ↔ ∀ j < 9, limb a j = limb b j :=
  ⟨limbs_eq_of_valN a b 9 ha hb, valN_congr a b 9⟩

theorem value_eq_zero_iff (a : Array U32 9#usize) : value a = 0 ↔ ∀ j < 9, limb a j = 0 := by
  rw [value_eq]
  constructor
  · intro h j hj; interval_cases j <;> omega
  · intro h
    rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
      h 5 (by omega), h 6 (by omega), h 7 (by omega), h 8 (by omega)]
    rfl

theorem eq_loop_spec (a b : Array U32 9#usize) :
    ultrahonk_core.field.mont.eq_loop a b 0#u32 0#usize ⦃ acc => (acc.val = 0 ↔ ∀ j < 9, limb a j = limb b j) ⦄ := by
  unfold ultrahonk_core.field.mont.eq_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.val)
    (inv := fun (acc, i) => i.val ≤ 9 ∧ (acc.val = 0 ↔ ∀ j < i.val, limb a j = limb b j))
  · rintro ⟨acc, i⟩ ⟨hi, hacc⟩
    unfold ultrahonk_core.field.mont.eq_loop.body ultrahonk_core.field.mont.N
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [i4_post, acc1_post, UScalar.val_or, Nat.or_eq_zero_iff, hacc, i3_post,
        UScalar.val_xor, xor_eq_zero, i1_post, i2_post, getElem_limb, getElem_limb]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact h1 j hj
        · rw [hj]; exact h2
      · intro h
        exact ⟨fun j hj => h j (by omega), h i.val (by omega)⟩
    all_goals
      have : i.val = 9 := by scalar_tac
      rw [this] at hacc; exact hacc
  · simp

end Carry

open Carry

/-- Field equality of two reduced values. -/
theorem eq_spec (a b : Array U32 9#usize) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.mont.eq a b ⦃ e => (e = true ↔ value a % r = value b % r) ⦄ := by
  unfold ultrahonk_core.field.mont.eq
  step with canonical_spec a ha as ⟨a1, ha1, hva⟩
  step with canonical_spec b hb as ⟨b1, hb1, hvb⟩
  step with eq_loop_spec as ⟨acc, hacc⟩
  simp only [WP.spec_ok, decide_eq_true_eq]
  rw [← hva, ← hvb, value_eq_iff a1 b1 ha1 hb1, ← hacc]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact UScalar.eq_of_val_eq h

namespace Carry

theorem is_zero_loop_spec (a : Array U32 9#usize) :
    ultrahonk_core.field.mont.is_zero_loop a 0#u32 0#u32 0#usize ⦃ z m =>
      (z.val = 0 ↔ ∀ j < 9, limb a j = 0) ∧
      (m.val = 0 ↔ ∀ j < 9, limb a j = limb ultrahonk_core.field.mont.MODULUS j) ⦄ := by
  unfold ultrahonk_core.field.mont.is_zero_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.2.val)
    (inv := fun (z, m, i) => i.val ≤ 9 ∧ (z.val = 0 ↔ ∀ j < i.val, limb a j = 0) ∧
      (m.val = 0 ↔ ∀ j < i.val, limb a j = limb ultrahonk_core.field.mont.MODULUS j))
  · rintro ⟨z, m, i⟩ ⟨hi, hz, hm⟩
    unfold ultrahonk_core.field.mont.is_zero_loop.body ultrahonk_core.field.mont.N
    step*
    · have e1 : i1.val = limb a i := by rw [i1_post, getElem_limb]
      have e2 : i2.val = limb ultrahonk_core.field.mont.MODULUS i := by rw [i2_post, getElem_limb]
      simp only [i4_post]
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [zero1_post, UScalar.val_or, Nat.or_eq_zero_iff, hz, e1]
        constructor
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact h1 j hj
          · rw [hj]; exact h2
        · intro h
          exact ⟨fun j hj => h j (by omega), h i.val (by omega)⟩
      · rw [r1_post, UScalar.val_or, Nat.or_eq_zero_iff, hm, i3_post, UScalar.val_xor,
          xor_eq_zero, e1, e2]
        constructor
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact h1 j hj
          · rw [hj]; exact h2
        · intro h
          exact ⟨fun j hj => h j (by omega), h i.val (by omega)⟩
    all_goals
      have : i.val = 9 := by scalar_tac
      rw [this] at hz hm; exact ⟨hz, hm⟩
  · simp

end Carry

/-- The zero test of a reduced value. -/
theorem is_zero_spec (a : Array U32 9#usize) (ha : Valid a) :
    ultrahonk_core.field.mont.is_zero a ⦃ z => (z = true ↔ value a % r = 0) ⦄ := by
  unfold ultrahonk_core.field.mont.is_zero
  step with is_zero_loop_spec a as ⟨z, m, hz, hm⟩
  have h2 := ha.2
  have hr : 0 < r := by unfold r; norm_num
  have key : value a % r = 0 ↔ value a = 0 ∨ value a = r := by
    constructor
    · intro h
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have : q < 2 := by
        by_contra hq2
        have : r * 2 ≤ r * q := Nat.mul_le_mul_left _ (by omega)
        omega
      interval_cases q
      · left; omega
      · right; omega
    · rintro (h | h)
      · rw [h]; rfl
      · rw [h, Nat.mod_self]
  rw [key, value_eq_zero_iff, ← value_MODULUS, value_eq_iff a _ ha.1 limbs29_MODULUS, ← hz, ← hm]
  simp only [WP.spec_ok, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · left; rw [h]; rfl
    · right; rw [h]; rfl
  · rintro (h | h)
    · left; exact UScalar.eq_of_val_eq h
    · right; exact UScalar.eq_of_val_eq h

namespace Carry

@[step] theorem mac_spec (acc x y : U64) :
    ultrahonk_core.field.mont.mac acc x y ⦃ z => z.val = (acc.val + x.val * y.val % 2^64) % 2^64 ⦄ := by
  unfold ultrahonk_core.field.mont.mac
  step*
  simp [i_post, U64.size, U64.numBits]

/-- `2r - a` for a reduced `a`. -/
theorem neg_spec (a : Array U32 9#usize) (ha : Valid a) :
    ultrahonk_core.field.mont.sbb ultrahonk_core.field.mont.TWO_R a ⦃ d c => Limbs29 d ∧ value d = 2 * r - value a ∧ c.val ≤ 1 ⦄ := by
  apply WP.spec_mono (sbb_spec ultrahonk_core.field.mont.TWO_R a limbs29_TWO_R ha.1)
  rintro ⟨d, c⟩ ⟨hd, hc, hv⟩
  have := value_lt d hd
  have := ha.2
  have := r_lt
  rw [value_TWO_R] at hv
  refine ⟨hd, ?_, hc⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
  · rw [h] at hv; omega
  · rw [h] at hv; omega

theorem scale_loop_spec (x : Array U32 9#usize) (hx : Limbs29 x) (k : U32) (hk : k.val ≤ 35) :
    ultrahonk_core.field.mont.scale_loop k x (Array.repeat 9#usize 0#u32) 0#u64 0#usize ⦃ o =>
      Limbs29 o ∧ ∃ c ≤ 35, value o + c * 2^261 = k.val * value x ⦄ := by
  unfold ultrahonk_core.field.mont.scale_loop
  apply loop.spec_decr_nat (measure := fun x => 9 - x.2.2.val)
    (inv := fun (o, c, i) => i.val ≤ 9 ∧ c.val ≤ 35 ∧ (∀ j < i.val, limb o j < 2^29) ∧
      valN o i.val + c.val * 2^(29*i.val) = k.val * valN x i.val)
  · rintro ⟨o, c, i⟩ ⟨hi, hc, ho, hv⟩
    unfold ultrahonk_core.field.mont.scale_loop.body ultrahonk_core.field.mont.N ultrahonk_core.field.mont.W
    step*
    · have hi9 : i.val < 9 := by scalar_tac
      have hxl := hx i.val hi9
      have hk32 : k.val < 2^32 := by scalar_tac
      have e1 : i2.val = limb x i := by
        rw [i2_post, UScalar.cast_val_eq, i1_post, getElem_limb]
        exact Nat.mod_eq_of_lt (by simp; omega)
      have e3 : i3.val = k.val := by
        rw [i3_post, UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by simp; omega)
      have hp : limb x i * k.val ≤ (2^29 - 1) * 35 := Nat.mul_le_mul (by omega) hk
      have et : t.val = c.val + limb x i * k.val := by
        rw [t_post, e1, e3]
        generalize limb x i * k.val = p at *
        omega
      have e5 : i5.val = t.val % 2^29 := by
        rw [i5_post, UScalar.val_and, i4_post, Nat.and_two_pow_sub_one_eq_mod]
      have e6 : i6.val = t.val % 2^29 := by
        rw [i6_post, UScalar.cast_val_eq, e5]
        exact Nat.mod_eq_of_lt (by simp; omega)
      have ec : c1.val = t.val / 2^29 := by rw [c1_post, Nat.shiftRight_eq_div_pow]
      rw [i7_post, a_post]
      refine ⟨by omega, by omega, norm_set o i i6 hi9 ho (by omega), ?_, by omega⟩
      rw [valN_succ, valN_succ, valN_set, limb_set_eq _ _ _ hi9]
      have h3 : 2^(29*(i.val+1)) = 2^29 * 2^(29*i.val) := by ring
      have hd : i6.val + 2^29 * c1.val = c.val + limb x i * k.val := by omega
      rw [h3]
      linear_combination hv + 2^(29*i.val) * hd
    all_goals
      have : i.val = 9 := by scalar_tac
      rw [this] at ho hv
      have e : 29 * 9 = 261 := rfl
      rw [e] at hv
      exact ⟨ho, c.val, hc, hv⟩
  · simp [valN]

end Carry

/-- `k * a`, or `k * (2r - a)` when `neg`, for a reduced `a` and `k ≤ 35`. -/
theorem scale_spec (a : Array U32 9#usize) (k : U32) (neg : Bool) (ha : Valid a)
    (hk : k.val ≤ 35) :
    ultrahonk_core.field.mont.scale a k neg ⦃ c => Limbs29 c ∧ value c ≤ 70 * r ∧
      value c = k.val * (if neg then 2 * r - value a else value a) ⦄ := by
  have h2 := ha.2
  have := r_lt
  have fin : ∀ x : Array U32 9#usize, Limbs29 x → value x ≤ 2 * r →
      ultrahonk_core.field.mont.scale_loop k x (Array.repeat 9#usize 0#u32) 0#u64 0#usize ⦃ c =>
        Limbs29 c ∧ value c ≤ 70 * r ∧ value c = k.val * value x ⦄ := by
    intro x hx hvx
    apply WP.spec_mono (scale_loop_spec x hx k hk)
    rintro o ⟨ho, c, hc, hv⟩
    have hb : k.val * value x ≤ 35 * (2 * r) := Nat.mul_le_mul hk hvx
    have := value_lt o ho
    have hc0 : c = 0 := by
      by_contra hne
      have : 2^261 ≤ c * 2^261 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
      linarith
    subst hc0
    refine ⟨ho, by linarith, by linarith⟩
  unfold ultrahonk_core.field.mont.scale
  split
  · rename_i hn
    step with neg_spec a ha as ⟨d, hd, hv, _⟩
    rcases d with ⟨d, c⟩
    apply WP.spec_bind (Pₘ := fun x => x = d)
    · exact (WP.spec_ok _).mpr rfl
    · intro x hx; subst hx
      simp only at hd hv
      apply WP.spec_mono (fin _ hd (by omega))
      intro o ho; rw [← hv]; exact ho
  · rename_i hn
    apply WP.spec_bind (Pₘ := fun x => x = a)
    · exact (WP.spec_ok _).mpr rfl
    · intro x hx; subst hx
      apply WP.spec_mono (fin _ ha.1 (by omega))
      intro o ho; exact ho
