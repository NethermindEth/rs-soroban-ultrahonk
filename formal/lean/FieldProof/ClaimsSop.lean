import FieldProof.ClaimsBase
/-! `sum_of_products` over slices of operands. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Claims

/-- A slice of kernel operands. -/
abbrev Ops := Slice (Array U32 9#usize)

/-- `a[0] * b[0] + ... + a[n-1] * b[n-1]`. -/
def S (a b : Ops) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, value (a.val[j]!) * value (b.val[j]!)

/-- Every operand of the first `n` terms is valid. -/
def AllValid (a b : Ops) (n : ℕ) : Prop := ∀ j < n, Valid (a.val[j]!) ∧ Valid (b.val[j]!)

theorem S_succ (a b : Ops) (n : ℕ) :
    S a b (n + 1) = S a b n + value (a.val[n]!) * value (b.val[n]!) := by
  simp [S, Finset.sum_range_succ]

theorem S_le (a b : Ops) (n : ℕ) (h : AllValid a b n) : S a b n ≤ n * (4 * r^2) := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S_succ]
    have h1 := ih (fun j hj => h j (by omega))
    obtain ⟨ha, hb⟩ := h n (by omega)
    have h2 : value (a.val[n]!) * value (b.val[n]!) ≤ (2 * r) * (2 * r) :=
      Nat.mul_le_mul ha.2.le hb.2.le
    have h3 : (2 * r) * (2 * r) = 4 * r^2 := by ring
    rw [h3] at h2
    rw [add_mul, one_mul]
    exact Nat.add_le_add h1 h2

/-- At most 42 terms: the sum is at most `168 r^2`. -/
theorem S_le_168 (a b : Ops) (n : ℕ) (h : AllValid a b n) (hn : n ≤ 42) :
    S a b n ≤ 168 * r^2 := by
  have h1 := S_le a b n h
  have h2 : n * (4 * r^2) ≤ 42 * (4 * r^2) := Nat.mul_le_mul_right _ hn
  have h3 : 42 * (4 * r^2) = 168 * r^2 := by ring
  omega

theorem idx (a : Ops) (i : Usize) (h : i.val < a.val.length) (x : Array U32 9#usize)
    (hx : x = a.val[i.val]) : x = a.val[i.val]! := by
  rw [hx, getElem!_pos a.val i.val h]


/-- `(2^29 - 1)^2` times 9: what one product adds to a column at most. -/
def P9 : ℕ := 9 * (536870911 * 536870911)

theorem carry_wide (s : Array U64 18#usize) : Carry.wide s = Products.wide s := rfl

theorem col17_le (s : Array U64 18#usize) : Products.col s 17 * 2^493 ≤ Products.wide s := by
  unfold Products.wide
  have := Finset.single_le_sum (f := fun k => Products.col s k * 2^(29*k))
    (fun _ _ => Nat.zero_le _) (show 17 ∈ Finset.range 18 by simp)
  simpa using this

theorem r2_557 : 168 * r^2 < 2^557 := by unfold r; norm_num
theorem r2_493 : 168 * r^2 < 2^29 * 2^493 := by unfold r; norm_num

/-- After a carry: column 17 is below `2^29`, since the sum is at most `168 r^2`. -/
theorem col17_lt (s : Array U64 18#usize) (h : Products.wide s ≤ 168 * r^2) :
    Products.col s 17 < 2^29 := by
  have h1 := col17_le s
  have h2 : Products.col s 17 * 2^493 < 2^29 * 2^493 := lt_of_le_of_lt (h1.trans h) r2_493
  exact Nat.lt_of_mul_lt_mul_right h2

theorem sop_carry (s : Array U64 18#usize) (p : Usize) (hp : p.val ≤ 6)
    (hs : ∀ k < 18, Products.col s k ≤ 2^29 + p.val * P9) (n : ℕ) (hw : Products.wide s = n)
    (hn : n ≤ 168 * r^2) :
    ultrahonk_core.field.mont.carry s ⦃ o => (∀ k < 18, Products.col o k ≤ 2^29) ∧ Products.wide o = n ⦄ := by
  have hs' : ∀ j < 17, Carry.col s j < 2^64 - 2^35 := by
    intro j hj
    have h1 := hs j (by omega)
    have h2 : p.val * P9 ≤ 6 * P9 := Nat.mul_le_mul_right _ hp
    show Products.col s j < _
    unfold P9 at *; omega
  have hw' : Carry.wide s < 2^557 := by
    rw [carry_wide, hw]; exact lt_of_le_of_lt hn r2_557
  apply WP.spec_mono (carry_spec s hs' hw')
  rintro o ⟨ho, hwo⟩
  rw [carry_wide, carry_wide, hw] at hwo
  refine ⟨fun k hk => ?_, hwo⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < 17 + 1 by omega) with hk | hk
  · exact (ho k hk).le
  · subst hk
    exact (col17_lt o (by rw [hwo]; exact hn)).le

theorem col_zero (k : ℕ) (hk : k < 18) : Products.col (Array.repeat 18#usize 0#u64) k = 0 := by
  unfold Products.col; simp [Array.repeat]
  interval_cases k <;> rfl

theorem sop_loop_spec (a b : Ops) (hn : a.val.length = b.val.length) (h42 : a.val.length ≤ 42)
    (hv : AllValid a b a.val.length) :
    ultrahonk_core.field.mont.sum_of_products_loop a b (Array.repeat 18#usize 0#u64) 0#usize 0#usize ⦃ s =>
      (∀ k < 18, Products.col s k ≤ 2^29 + 6 * P9) ∧ Products.wide s = S a b a.val.length ⦄ := by
  unfold ultrahonk_core.field.mont.sum_of_products_loop
  apply loop.spec_decr_nat (measure := fun p => a.val.length - p.2.2.val)
    (inv := fun p => p.2.2.val ≤ a.val.length ∧ p.2.1.val ≤ 6 ∧
      (∀ k < 18, Products.col p.1 k ≤ 2^29 + p.2.1.val * P9) ∧
      Products.wide p.1 = S a b p.2.2.val)
  · rintro ⟨s, p, i⟩ ⟨hi, hp, hs, hw⟩
    dsimp only at hi hp hs hw
    unfold ultrahonk_core.field.mont.sum_of_products_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < a.val.length := by simpa using hlt
      have hSi : S a b i.val ≤ 168 * r^2 :=
        S_le_168 a b i.val (fun j hj => hv j (by omega)) (by omega)
      apply WP.spec_bind (Pₘ := fun (q : Array U64 18#usize × Usize) => q.2.val ≤ 5 ∧
        (∀ k < 18, Products.col q.1 k ≤ 2^29 + q.2.val * P9) ∧ Products.wide q.1 = S a b i.val)
      · split
        · apply WP.spec_bind (sop_carry s p hp hs _ hw hSi); rintro o ⟨ho, hwo⟩
          simp only [WP.spec_ok]
          refine ⟨by simp, fun k hk => ?_, hwo⟩
          have := ho k hk
          simpa using this
        · rename_i h6
          simp only [WP.spec_ok]
          have : p.val ≠ 6 := by
            intro h; apply h6; unfold ultrahonk_core.field.mont.TERMS_PER_CARRY; exact UScalar.eq_of_val_eq (by simp [h])
          exact ⟨by omega, hs, hw⟩
      · rintro ⟨s1, p1⟩ ⟨hp1, hs1, hw1⟩
        dsimp only at hp1 hs1 hw1
        obtain ⟨ha, hb⟩ := hv i.val hlt'
        step as ⟨x, hx⟩
        have ex := idx a i hlt' x hx
        step as ⟨y, hy⟩
        have ey := idx b i (by omega) y hy
        rw [← ex] at ha; rw [← ey] at hb
        have hB : 2^29 + p1.val * P9 + 9 * (536870911 * 536870911) < 2^64 := by
          have : p1.val * P9 ≤ 5 * P9 := Nat.mul_le_mul_right _ hp1
          unfold P9 at *; omega
        apply WP.spec_bind (Products.accumulate_spec s1 x y _
          (fun j hj => by have := ha.1 j hj; omega) (fun j hj => by have := hb.1 j hj; omega)
          hs1 hB)
        rintro s2 ⟨hs2, hw2⟩
        step as ⟨p2, hp2⟩
        step as ⟨i2, hi2⟩
        refine ⟨by omega, by omega, fun k hk => ?_, ?_, by omega⟩
        · have h1 := hs2 k hk
          have hP : P9 = 9 * (536870911 * 536870911) := rfl
          rw [← hP] at h1
          rw [hp2, add_mul, one_mul]
          linarith
        · rw [hw2, hw1, hi2, S_succ, ← ex, ← ey]
    · rename_i hge
      simp only [WP.spec_ok]
      have : i.val = a.val.length := by simp at hge; omega
      rw [← this]
      refine ⟨fun k hk => ?_, hw⟩
      have := hs k hk
      have : p.val * P9 ≤ 6 * P9 := Nat.mul_le_mul_right _ hp
      omega
  · refine ⟨by simp, by simp, fun k hk => ?_, ?_⟩
    · rw [col_zero k hk]; exact Nat.zero_le _
    · dsimp only
      have h0 : (0#usize).val = 0 := by simp
      rw [h0]
      simp only [S, Finset.range_zero, Finset.sum_empty]
      unfold Products.wide
      exact Finset.sum_eq_zero fun k hk => by rw [col_zero k (by simpa using hk), zero_mul]

theorem massert_ok (b : Prop) [Decidable b] (h : b) : massert b ⦃ _ => True ⦄ := by
  simp [massert, h]

theorem sop_spec (a b : Ops) (hn : a.val.length = b.val.length) (h42 : a.val.length ≤ 42)
    (hv : AllValid a b a.val.length) :
    ultrahonk_core.field.mont.sum_of_products a b ⦃ c => Valid c ∧ value c * 2^261 ≡ S a b a.val.length [MOD r] ⦄ := by
  unfold ultrahonk_core.field.mont.sum_of_products
  dsimp only
  apply WP.spec_bind (massert_ok _ (UScalar.eq_of_val_eq (by simp [hn]))); intro _ _
  apply WP.spec_bind (massert_ok _ (by unfold ultrahonk_core.field.mont.MAX_TERMS; scalar_tac)); intro _ _
  apply WP.spec_bind (sop_loop_spec a b hn h42 hv); rintro s ⟨hs, hw⟩
  have hS : Products.wide s < r * 2^261 := by
    rw [hw]
    exact Products.r_sq_bound 168 (by norm_num) _ (S_le_168 a b _ hv h42)
  apply WP.spec_mono (Products.montgomery_reduce_spec s
    (fun k hk => by have := hs k hk; unfold P9 at this; omega) hS)
  rintro c ⟨hc, e⟩
  exact ⟨hc, by rw [← hw]; exact e⟩

end Claims
