import FieldProof.RelRefBase
/-! The reference's `batch_inverse` of `src/reference_shplemini.rs`, for arrays of any length: it
fails exactly when an entry is zero, and otherwise inverts every entry. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace BatchInverse

open Claims (U4)
open Sumcheck (F mul_mod_F)
open Rel (RV)

/-- Entry `k` of `a` as a field element. -/
def fa {n : Usize} (a : Array U4 n) (k : ℕ) : F := (u256 (a.val[k]!) : F)

/-- Every entry of `a` below index `m` is below `r`. -/
def Red {n : Usize} (a : Array U4 n) (m : ℕ) : Prop := ∀ k < m, u256 (a.val[k]!) < r

/-! ### Arrays and small operations -/

/-- Setting entry `i` leaves every other entry. -/
theorem aset_ne {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (k : ℕ)
    (h : k ≠ i.val) : (a.set i x).val[k]! = a.val[k]! := by
  have := Array.getElem!_Nat_set_ne a i k x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  exact this

/-- Setting entry `i < n` puts `x` there. -/
theorem aset_eq {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : (a.set i x).val[i.val]! = x := by
  simp [h]

/-- Setting entry `i = k < n` puts `x` at `k`. -/
theorem aset_eq' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (k : ℕ)
    (hk : i.val = k) (h : k < n.val) : (a.set i x).val[k]! = x := by
  subst hk; exact aset_eq a i x h

/-- An index read of entry `k` is `a.val[k]!`. -/
theorem idx' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : ℕ) (y : α)
    (hk : k < a.val.length) (hy : y = a.val[k]) : y = a.val[k]! := by
  rw [hy, getElem!_pos a.val k hk]

/-- An index read of an entry below `r`. -/
theorem idx_RV {n : Usize} (a : Array U4 n) (k : ℕ) (y : U4) (hk : k < a.val.length)
    (hy : y = a.val[k]) (hr : u256 (a.val[k]!) < r) : RV y (fa a k) := by
  rw [idx' a k y hk hy]; exact ⟨hr, rfl⟩

theorem mul_RV (x y : U4) (a b : F) (hx : (u256 x : F) = a) (hy : (u256 y : F) = b) :
    reference.mul_mod x y ⦃ z => RV z (a * b) ⦄ :=
  spec_mono (mul_mod_F x y) fun z hz => ⟨hz.1, by rw [hz.2, hx, hy]⟩

theorem is_zero_RV (x : U4) (a : F) (hx : RV x a) :
    reference_sumcheck.is_zero x ⦃ b => (b = true ↔ a = 0) ⦄ :=
  spec_mono (Sumcheck.is_zero_spec x hx.1) fun b hb => by rw [← hx.2]; exact hb

theorem inverse_RV (x : U4) (a : F) (hx : RV x a) :
    reference_sumcheck.inverse x ⦃ z => RV z a⁻¹ ⦄ :=
  spec_mono (Sumcheck.inverse_spec x) fun z hz =>
    ⟨hz.1, by rw [hz.2, Sumcheck.pow_r_sub_two, hx.2]⟩

/-! ### The three functions -/

/-- The product of the first `m` entries. -/
noncomputable def pre {n : Usize} (v : Array U4 n) (m : ℕ) : F := ∏ j ∈ Finset.range m, fa v j

theorem pre_succ {n : Usize} (v : Array U4 n) (m : ℕ) : pre v (m + 1) = pre v m * fa v m := by
  rw [pre, pre, Finset.prod_range_succ]

theorem pre_ne {n : Usize} (v : Array U4 n) (m : ℕ) (h : ∀ j < m, fa v j ≠ 0) : pre v m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j hj => h j (Finset.mem_range.mp hj)

theorem pre_eq_zero {n : Usize} (v : Array U4 n) (m : ℕ) :
    pre v m = 0 ↔ ∃ j < m, fa v j = 0 := by
  rw [pre, Finset.prod_eq_zero_iff]
  simp

theorem prefix_products_spec {N : Usize} (v o : Array U4 N) (n : Usize) (h1 : 1 ≤ n.val)
    (hn : n.val ≤ N.val) (hv : Red v n.val) :
    reference_shplemini.prefix_products v o n ⦃ q =>
      ∀ i < n.val, RV (q.val[i]!) (pre v (i + 1)) ⦄ := by
  unfold reference_shplemini.prefix_products reference_shplemini.prefix_products_loop
  step as ⟨x, hxe⟩
  have hx := idx_RV v _ x (by simpa using (by omega : 0 < N.val)) hxe (hv _ (by scalar_tac))
  step as ⟨q0, hq0⟩
  apply loop.spec_decr_nat (measure := fun s => n.val - s.2.val)
    (inv := fun s => 1 ≤ s.2.val ∧ s.2.val ≤ n.val ∧
      ∀ i < s.2.val, RV (s.1.val[i]!) (pre v (i + 1)))
  · rintro ⟨q, i⟩ ⟨h1i, hin, hq⟩
    unfold reference_shplemini.prefix_products_loop.body
    dsimp only at h1i hin hq ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨y, hye⟩
      have hy := idx' q i1.val y (by scalar_tac) hye
      have hq1 := hq i1.val (by omega)
      have hyr := hq1
      rw [← hy] at hyr
      step as ⟨w, hwe⟩
      have hw := idx_RV v i.val w (by scalar_tac) hwe (hv i.val (by omega))
      step with mul_RV y w _ _ hyr.2 hw.2 as ⟨m, hm⟩
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [ha]
      by_cases e : k = i.val
      · subst e
        rw [aset_eq _ _ _ (by scalar_tac)]
        refine ⟨hm.1, ?_⟩
        rw [hm.2, show i1.val + 1 = i.val by omega, pre_succ]
      · rw [aset_ne _ _ _ _ e]; exact hq k (by omega)
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hq; exact hq
  · refine ⟨by simp, by simpa using h1, fun k hk => ?_⟩
    dsimp only at hk ⊢
    have : k = 0 := by simp at hk; omega
    subst this
    rw [hq0, aset_eq' _ _ _ 0 (by simp) (by omega)]
    refine ⟨hx.1, ?_⟩
    rw [hx.2, pre_succ, pre]
    simp

theorem sweep_spec {N : Usize} (v o : Array U4 N) (n : Usize) (inv : U4) (h1 : 1 ≤ n.val)
    (hn : n.val ≤ N.val) (hv : Red v n.val) (hnz : ∀ i < n.val, fa v i ≠ 0)
    (ho : ∀ i < n.val, RV (o.val[i]!) (pre v (i + 1))) (hinv : RV inv (pre v n.val)⁻¹) :
    reference_shplemini.sweep v o n inv ⦃ q => ∀ i < n.val, RV (q.val[i]!) (fa v i)⁻¹ ⦄ := by
  unfold reference_shplemini.sweep reference_shplemini.sweep_loop
  apply spec_bind (Pₘ := fun p => RV p.2 (fa v 0)⁻¹ ∧
    ∀ k, 1 ≤ k → k < n.val → RV (p.1.val[k]!) (fa v k)⁻¹)
  · apply loop.spec_decr_nat (measure := fun s => s.2.2.val)
      (inv := fun s => 1 ≤ s.2.2.val ∧ s.2.2.val ≤ n.val ∧ RV s.2.1 (pre v s.2.2.val)⁻¹ ∧
        (∀ k < s.2.2.val, RV (s.1.val[k]!) (pre v (k + 1))) ∧
        ∀ k, s.2.2.val ≤ k → k < n.val → RV (s.1.val[k]!) (fa v k)⁻¹)
    · rintro ⟨q, ac, i⟩ ⟨h1i, hin, hac, hlo, hhi⟩
      unfold reference_shplemini.sweep_loop.body
      dsimp only at h1i hin hac hlo hhi ⊢
      split
      · step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨y, hye⟩
        have hy := idx' q i2.val y (by scalar_tac) hye
        have hq2 := hlo i2.val (by omega)
        have hyr := hq2
        rw [← hy] at hyr
        step with mul_RV ac y _ _ hac.2 hyr.2 as ⟨m, hm⟩
        step as ⟨a, ha⟩
        step as ⟨w, hwe⟩
        have hw := idx_RV v i1.val w (by scalar_tac) hwe (hv i1.val (by omega))
        step with mul_RV ac w _ _ hac.2 hw.2 as ⟨ac1, hac1⟩
        have hP : pre v i.val = pre v (i1.val) * fa v i1.val := by
          rw [show i.val = i1.val + 1 by omega, pre_succ]
        have hPn : pre v i1.val ≠ 0 := pre_ne v _ fun j hj => hnz j (by omega)
        have hfn : fa v i1.val ≠ 0 := hnz _ (by omega)
        refine ⟨by omega, by omega, ⟨hac1.1, ?_⟩, fun k hk => ?_, fun k hk hkn => ?_, by omega⟩
        · rw [hac1.2, hP]; field_simp
        · rw [ha, aset_ne _ _ _ _ (by omega)]; exact hlo k (by omega)
        · rw [ha]
          by_cases e : k = i1.val
          · subst e
            rw [aset_eq _ _ _ (by scalar_tac)]
            refine ⟨hm.1, ?_⟩
            rw [hm.2, hP, show i2.val + 1 = i1.val by omega]
            field_simp
          · rw [aset_ne _ _ _ _ e]; exact hhi k (by omega) hkn
      · have : i.val = 1 := by scalar_tac
        simp only [spec_ok]
        rw [this] at hac hhi
        refine ⟨⟨hac.1, by rw [hac.2, pre]; simp⟩, fun k hk hkn => hhi k hk hkn⟩
    · dsimp only
      exact ⟨h1, le_refl _, hinv, ho, fun k hk hkn => by omega⟩
  · rintro ⟨q, ac⟩ ⟨hac, hq⟩
    dsimp only at hac hq
    step as ⟨q1, hq1⟩
    rename_i k hk
    rw [hq1]
    by_cases e : k = 0
    · subst e
      rw [aset_eq' _ _ _ 0 (by simp) (by omega)]
      exact hac
    · rw [aset_ne _ _ _ _ (by simp; omega)]; exact hq k (by omega) hk

theorem batch_inverse_spec {N : Usize} (v o : Array U4 N) (n : Usize) (hn : n.val ≤ N.val)
    (hv : Red v n.val) :
    reference_shplemini.batch_inverse v o n ⦃ b q =>
      (b = true ↔ ∀ i < n.val, fa v i ≠ 0) ∧
      (b = true → ∀ i < n.val, RV (q.val[i]!) (fa v i)⁻¹) ⦄ := by
  unfold reference_shplemini.batch_inverse
  split
  · rename_i h0
    rw [spec_ok]
    have : n.val = 0 := by rw [h0]; rfl
    exact ⟨⟨fun _ i hi => by omega, fun _ => by trivial⟩, fun _ i hi => by omega⟩
  · rename_i h0
    have h1 : 1 ≤ n.val := by
      rcases Nat.eq_zero_or_pos n.val with e | e
      · exact absurd (by scalar_tac) h0
      · exact e
    step with prefix_products_spec v o n h1 hn hv as ⟨q, hq⟩
    step as ⟨i, hi⟩
    step as ⟨x, hxe⟩
    have hx := idx' q i.val x (by scalar_tac) hxe
    have hqi := hq i.val (by omega)
    rw [show i.val + 1 = n.val by omega] at hqi
    rw [← hx] at hqi
    step with is_zero_RV x _ hqi as ⟨b, hb⟩
    split
    · rename_i hbt
      rw [spec_ok]
      have hz := hb.mp hbt
      obtain ⟨j, hj, hj0⟩ := (pre_eq_zero v n.val).mp hz
      exact ⟨⟨fun h => (by cases h), fun h => absurd hj0 (h j hj)⟩, fun h => by cases h⟩
    · rename_i hbt
      have hnz : pre v n.val ≠ 0 := fun e => hbt (hb.mpr e)
      have hall : ∀ j < n.val, fa v j ≠ 0 := fun j hj e =>
        hnz ((pre_eq_zero v n.val).mpr ⟨j, hj, e⟩)
      step as ⟨x1, hx1e⟩
      have hx1 : x1 = x := by rw [hx1e, hxe]
      have hx1r := hqi
      rw [← hx1] at hx1r
      step with inverse_RV x1 _ hx1r as ⟨iv, hiv⟩
      step with sweep_spec v q n iv h1 hn hv hall hq hiv as ⟨q2, hq2⟩
      exact ⟨⟨fun _ => hall, fun _ => by trivial⟩, fun _ => hq2⟩

end BatchInverse
