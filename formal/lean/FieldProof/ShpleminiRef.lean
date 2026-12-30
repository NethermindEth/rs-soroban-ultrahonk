import FieldProof.ShpleminiDefs
import FieldProof.TranscriptBytes
import FieldProof.ClaimsSop
import FieldProof.ParserCore
/-! Specs of the parts of the reference `batch_opening_claim` in `src/reference_shplemini.rs`, up
to the fold terms: on inputs below `r`, each part gives the value of the model. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Claims (U4)
open Sumcheck (F mul_mod_F add_mod_F sub_mod_F)
open Consistency (fa Red)

/-! ### Arrays -/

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

/-- An index read of entry `k`, for a red array, is below `r` and holds `fa a k`. -/
theorem idx {n : Usize} (a : Array U4 n) (k : ℕ) (y : U4) (hk : k < a.val.length)
    (hy : y = a.val[k]) (hr : u256 (a.val[k]!) < r) : u256 y < r ∧ (u256 y : F) = fa a k := by
  rw [Consistency.index_eq a k y hk hy]
  exact ⟨hr, rfl⟩

/-- An index read of entry `k` is `a.val[k]!`. -/
theorem idx' {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (k : ℕ) (y : α)
    (hk : k < a.val.length) (hy : y = a.val[k]) : y = a.val[k]! := by
  rw [hy, getElem!_pos a.val k hk]

/-- A value below `r` and its field element. -/
def RV (x : U4) (v : F) : Prop := u256 x < r ∧ (u256 x : F) = v

/-! ### Small operations -/

theorem one_RV : crypto_bigint.uint.Uint.ONE 4#usize ⦃ z => RV z 1 ⦄ :=
  spec_mono Claims.one_spec fun z hz => by
    rw [RV, hz]; exact ⟨by unfold r; norm_num, by simp⟩

theorem zero_RV : crypto_bigint.uint.Uint.ZERO 4#usize ⦃ z => RV z 0 ⦄ :=
  spec_mono Claims.zero_spec fun z hz => by
    rw [RV, hz]; exact ⟨by unfold r; norm_num, by simp⟩

theorem two_RV : crypto_bigint.uint.from.Uint.from_u64 4#usize 2#u64 ⦃ z => RV z 2 ⦄ := by
  unfold crypto_bigint.uint.from.Uint.from_u64 crypto_bigint.limb.Limb.ZERO
  step*
  have e : u256 { limbs := limbs1 } = 2 := by
    simp [u256, word, Finset.sum_range_succ, *]
  rw [RV, e]
  exact ⟨by unfold r; norm_num, by norm_num⟩

theorem mul_RV (x y : U4) (a b : F) (hx : (u256 x : F) = a) (hy : (u256 y : F) = b) :
    reference.mul_mod x y ⦃ z => RV z (a * b) ⦄ :=
  spec_mono (mul_mod_F x y) fun z hz => ⟨hz.1, by rw [hz.2, hx, hy]⟩

theorem add_RV (x y : U4) (a b : F) (hx : RV x a) (hy : RV y b) :
    reference.add_mod x y ⦃ z => RV z (a + b) ⦄ :=
  spec_mono (add_mod_F x y hx.1 hy.1) fun z hz => ⟨hz.1, by rw [hz.2, hx.2, hy.2]⟩

theorem sub_RV (x y : U4) (a b : F) (hx : RV x a) (hy : RV y b) :
    reference.sub_mod x y ⦃ z => RV z (a - b) ⦄ :=
  spec_mono (sub_mod_F x y hx.1 hy.1) fun z hz => ⟨hz.1, by rw [hz.2, hx.2, hy.2]⟩

theorem neg_RV (x : U4) (a : F) (hx : RV x a) :
    reference_shplemini.neg x ⦃ z => RV z (-a) ⦄ := by
  unfold reference_shplemini.neg
  step with zero_RV as ⟨o, ho⟩
  exact spec_mono (sub_RV o x 0 a ho hx) fun z hz => ⟨hz.1, by rw [hz.2]; ring⟩

theorem is_zero_RV (x : U4) (a : F) (hx : RV x a) :
    reference_sumcheck.is_zero x ⦃ b => (b = true ↔ a = 0) ⦄ :=
  spec_mono (Consistency.is_zero_F x hx.1) fun b hb => by rw [← hx.2]; exact hb

theorem inverse_RV (x : U4) (a : F) (hx : RV x a) :
    reference_sumcheck.inverse x ⦃ z => RV z a⁻¹ ⦄ :=
  spec_mono (Sumcheck.inverse_spec x) fun z hz =>
    ⟨hz.1, by rw [hz.2, Sumcheck.pow_r_sub_two, hx.2]⟩

/-- An index read of a red entry. -/
theorem idx_RV {n : Usize} (a : Array U4 n) (k : ℕ) (y : U4) (hk : k < a.val.length)
    (hy : y = a.val[k]) (hr : u256 (a.val[k]!) < r) : RV y (fa a k) :=
  idx a k y hk hy hr

/-! ### `compute_squares` -/

theorem compute_squares_spec (R : U4) (n : Usize) (hR : u256 R < r) (h1 : 1 ≤ n.val)
    (hn : n.val ≤ 25) :
    reference_shplemini.compute_squares R n ⦃ q =>
      ∀ i < n.val, RV (q.val[i]!) ((u256 R : F) ^ 2 ^ i) ⦄ := by
  unfold reference_shplemini.compute_squares reference_shplemini.compute_squares_loop
  step with Claims.zero_spec as ⟨z, hz⟩
  step as ⟨q0, hq0⟩
  apply loop.spec_decr_nat (measure := fun s => n.val - s.2.val)
    (inv := fun s => 1 ≤ s.2.val ∧ s.2.val ≤ n.val ∧
      ∀ i < s.2.val, RV (s.1.val[i]!) ((u256 R : F) ^ 2 ^ i))
  · rintro ⟨q, i⟩ ⟨h1i, hin, hq⟩
    unfold reference_shplemini.compute_squares_loop.body
    dsimp only at h1i hin hq ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hxe⟩
      step as ⟨y, hye⟩
      have hx := idx' q i1.val x (by scalar_tac) hxe
      have hy := idx' q i1.val y (by scalar_tac) hye
      have hq1 := hq i1.val (by omega)
      have hxr := hq1
      rw [← hx] at hxr
      have hyr := hq1
      rw [← hy] at hyr
      step with mul_RV x y _ _ hxr.2 hyr.2 as ⟨m, hm⟩
      step as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [ha]
      by_cases e : k = i.val
      · subst e
        rw [aset_eq _ _ _ (by scalar_tac)]
        refine ⟨hm.1, ?_⟩
        rw [hm.2, ← pow_add, ← two_mul, hi1, ← pow_succ']
        congr 2; omega
      · rw [aset_ne _ _ _ _ e]; exact hq k (by omega)
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hq; exact hq
  · refine ⟨by simp, by simpa using h1, fun k hk => ?_⟩
    dsimp only at hk ⊢
    have : k = 0 := by simp at hk; omega
    subst this
    rw [hq0, aset_eq' _ _ _ 0 (by simp) (by simp)]
    exact ⟨hR, by simp⟩

/-! ### `batch_inverse` and `any_zero` -/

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
  have hx := idx_RV v _ x (by simp; omega) hxe (hv _ (by scalar_tac))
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

theorem any_zero_spec (xs : Array U4 78#usize) (n : Usize) (hn : n.val ≤ 78)
    (hr : Red xs n.val) :
    reference_shplemini.any_zero xs n ⦃ b => (b = true ↔ ∃ i < n.val, fa xs i = 0) ⦄ := by
  unfold reference_shplemini.any_zero reference_shplemini.any_zero_loop
  apply loop.spec_decr_nat (measure := fun i => n.val - i.val)
    (inv := fun i => i.val ≤ n.val ∧ ∀ k < i.val, fa xs k ≠ 0)
  · rintro i ⟨hin, hk⟩
    unfold reference_shplemini.any_zero_loop.body
    split
    · step as ⟨y, hye⟩
      have hy := idx_RV xs i.val y (by scalar_tac) hye (hr i.val (by scalar_tac))
      step with is_zero_RV y _ hy as ⟨b, hb⟩
      split
      · rename_i hbt
        rw [spec_ok]
        exact ⟨fun _ => ⟨i.val, by scalar_tac, hb.mp hbt⟩, fun _ => by trivial⟩
      · rename_i hbt
        step as ⟨i1, hi1⟩
        have hall : ∀ k < i1.val, fa xs k ≠ 0 := fun k hk' => by
          by_cases e : k = i.val
          · subst e; exact fun e => hbt (hb.mpr e)
          · exact hk k (by omega)
        exact ⟨by scalar_tac, hall, by scalar_tac⟩
    · have : i.val = n.val := by scalar_tac
      rw [spec_ok]
      exact ⟨fun h => (by cases h), fun ⟨j, hj, e⟩ => absurd e (hk j (by omega))⟩
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-! ### Denominators -/

theorem fold_denominators_spec (s : Scalars) (d : Array U4 78#usize) (q u : Array U4 25#usize)
    (n : Usize) (hn : s.n = n.val) (h25 : n.val ≤ 25)
    (hq : ∀ i < n.val, RV (q.val[i]!) (sq s i)) (hu : ∀ k < 25, RV (u.val[k]!) (s.u k))
    (hd : ∀ i < 3, RV (d.val[i]!) (den s i)) :
    reference_shplemini.fold_denominators d q u n ⦃ d' =>
      ∀ i < 3 + n.val, RV (d'.val[i]!) (den s i) ⦄ := by
  unfold reference_shplemini.fold_denominators reference_shplemini.fold_denominators_loop
  step with one_RV as ⟨o, ho⟩
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.val)
    (inv := fun st => st.2.val ≤ n.val ∧ ∀ i < 3 + st.2.val, RV (st.1.val[i]!) (den s i))
  · rintro ⟨d, i⟩ ⟨hin, hd⟩
    unfold reference_shplemini.fold_denominators_loop.body
    dsimp only at hin hd ⊢
    split
    · have hi : i.val < n.val := by scalar_tac
      step as ⟨x, hxe⟩
      have hx := hq i.val hi
      rw [← idx' q i.val x (by scalar_tac) hxe] at hx
      step as ⟨y, hye⟩
      have hy := hu i.val (by omega)
      rw [← idx' u i.val y (by scalar_tac) hye] at hy
      step with sub_RV o y _ _ ho hy as ⟨a, ha⟩
      step with mul_RV x a _ _ hx.2 ha.2 as ⟨b, hb⟩
      step with add_RV b y _ _ hb hy as ⟨c, hc⟩
      step as ⟨i1, hi1⟩
      step as ⟨d1, hd1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [hd1]
      by_cases e : k = i1.val
      · rw [aset_eq' _ _ _ k e.symm (by scalar_tac), e, hi1, den_fold s i.val (by omega)]
        exact hc
      · rw [aset_ne _ _ _ _ e]; exact hd k (by omega)
    · have : i.val = n.val := by scalar_tac
      rw [spec_ok]
      rw [this] at hd; exact hd
  · exact ⟨by simp, by simpa using hd⟩

theorem pair_denominators_spec (s : Scalars) (d : Array U4 78#usize) (z : U4)
    (q : Array U4 25#usize) (n : Usize) (hn : s.n = n.val) (h1 : 1 ≤ n.val) (h25 : n.val ≤ 25)
    (hz : RV z s.z) (hq : ∀ i < n.val, RV (q.val[i]!) (sq s i))
    (hd : ∀ i < 3 + n.val, RV (d.val[i]!) (den s i)) :
    reference_shplemini.pair_denominators d z q n ⦃ d' =>
      ∀ i < 3 * n.val + 1, RV (d'.val[i]!) (den s i) ⦄ := by
  unfold reference_shplemini.pair_denominators reference_shplemini.pair_denominators_loop
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.val)
    (inv := fun st => st.2.val + 1 ≤ n.val ∧
      ∀ i < 3 + n.val + 2 * st.2.val, RV (st.1.val[i]!) (den s i))
  · rintro ⟨d, i⟩ ⟨hin, hd⟩
    unfold reference_shplemini.pair_denominators_loop.body
    dsimp only at hin hd ⊢
    step as ⟨i1, hi1⟩
    split
    · have hi : i1.val < n.val := by scalar_tac
      step as ⟨x, hxe⟩
      have hx := hq i1.val hi
      rw [← idx' q i1.val x (by scalar_tac) hxe] at hx
      step with sub_RV z x _ _ hz hx as ⟨a, ha⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨d1, hd1⟩
      step as ⟨y, hye⟩
      have hy := hq i1.val hi
      rw [← idx' q i1.val y (by scalar_tac) hye] at hy
      step with add_RV z y _ _ hz hy as ⟨b, hb⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨d2, hd2⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [hd2]
      by_cases e6 : k = i6.val
      · rw [aset_eq' _ _ _ k e6.symm (by scalar_tac), e6, hi6, hi5, hi2, hi3, ← hn,
          den_neg s i.val (by omega)]
        rw [hi1] at hb
        exact hb
      · rw [aset_ne _ _ _ _ e6, hd1]
        by_cases e4 : k = i4.val
        · rw [aset_eq' _ _ _ k e4.symm (by scalar_tac), e4, hi4, hi2, hi3, ← hn,
            den_pos s i.val (by omega)]
          rw [hi1] at ha
          exact ha
        · rw [aset_ne _ _ _ _ e4]; exact hd k (by omega)
    · have : i1.val = n.val := by scalar_tac
      rw [spec_ok]
      intro k hk
      exact hd k (by omega)
  · exact ⟨by simp; omega, by simpa using hd⟩

theorem gN_lt : Consistency.gN < r := by unfold Consistency.gN r; norm_num

/-- The reference decodes `SUBGROUP_GENERATOR` to `g`. -/
theorem generator_RV :
    reference_transcript.decode reference_shplemini.SUBGROUP_GENERATOR ⦃ x =>
      RV x Consistency.g ⦄ :=
  spec_mono (Tx.decode_spec _) fun x hx => by
    have e : Consistency.Core.beNum reference_shplemini.SUBGROUP_GENERATOR = Consistency.gN := by
      unfold reference_shplemini.SUBGROUP_GENERATOR; decide
    have h' : u256 x = Consistency.gN := by rw [hx, e, Nat.mod_eq_of_lt gN_lt]
    exact ⟨by rw [h']; exact gN_lt, by rw [h']; rfl⟩

/-- Every entry of `inverted_denominators` is the inverse of the model's denominator, or
`none` when one is zero. -/
theorem inverted_denominators_spec (s : Scalars) (zk : Bool) (tp : reference_transcript.Transcript)
    (q : Array U4 25#usize) (n : Usize) (hzk : s.zk = zk) (hn : s.n = n.val) (h1 : 1 ≤ n.val)
    (h25 : n.val ≤ 25) (hz : RV tp.shplonk_z s.z) (hR : RV tp.gemini_r s.R)
    (hu : ∀ k < 25, RV (tp.sumcheck_u_challenges.val[k]!) (s.u k))
    (hq : ∀ i < n.val, RV (q.val[i]!) (sq s i)) :
    reference_shplemini.inverted_denominators zk tp q n ⦃ o =>
      (o = none ↔ ∃ i < batchSize s, den s i = 0) ∧
      ∀ w, o = some w → ∀ i < batchSize s, RV (w.val[i]!) (di s i) ⦄ := by
  unfold reference_shplemini.inverted_denominators
  step with one_RV as ⟨o, ho⟩
  step as ⟨i, hi⟩
  step as ⟨fe, hfe⟩
  step with zero_RV as ⟨zr, hzr⟩
  step as ⟨x, hxe⟩
  have hx := hq 0 (by omega)
  rw [← idx' q _ x (by simp) hxe] at hx
  step with sub_RV tp.shplonk_z x _ _ hz hx as ⟨a, ha⟩
  step as ⟨d1, hd1⟩
  step with add_RV tp.shplonk_z x _ _ hz hx as ⟨b, hb⟩
  step as ⟨d2, hd2⟩
  step as ⟨d3, hd3⟩
  have hD3 : ∀ k < 3, RV (d3.val[k]!) (den s k) := by
    intro k hk
    rw [hd3, hd2, hd1]
    interval_cases k
    · rw [aset_ne _ _ _ _ (by simp), aset_ne _ _ _ _ (by simp), aset_eq' _ _ _ 0 (by simp) (by simp)]
      simpa [den] using ha
    · rw [aset_ne _ _ _ _ (by simp), aset_eq' _ _ _ 1 (by simp) (by simp)]
      simpa [den] using hb
    · rw [aset_eq' _ _ _ 2 (by simp) (by simp)]
      simpa [den] using hR
  step with fold_denominators_spec s d3 q tp.sumcheck_u_challenges n hn h25 hq hu hD3 as ⟨d4, hd4⟩
  step with pair_denominators_spec s d4 tp.shplonk_z q n hn h1 h25 hz hq hd4 as ⟨d5, hd5⟩
  apply spec_bind (Pₘ := fun pr => pr.2.val = batchSize s ∧ pr.2.val ≤ 78 ∧
    ∀ k < batchSize s, RV (pr.1.val[k]!) (den s k))
  · split
    · rename_i hz1
      step with generator_RV as ⟨g, hg⟩
      step with mul_RV g tp.gemini_r _ _ hg.2 hR.2 as ⟨m, hm⟩
      step with sub_RV tp.shplonk_z m _ _ hz hm as ⟨c, hc⟩
      step as ⟨d6, hd6⟩
      step with sub_RV tp.shplonk_z o _ _ hz ho as ⟨e, he⟩
      step as ⟨i1, hi1⟩
      step as ⟨d7, hd7⟩
      step as ⟨bs, hbs⟩
      have hbsz : batchSize s = 3 * n.val + 3 := by
        unfold batchSize foldEnd; rw [hzk, hz1, hn]; simp
      refine ⟨by rw [hbsz]; scalar_tac, by scalar_tac, fun k hk => ?_⟩
      rw [hd7]
      by_cases e1 : k = i1.val
      · rw [aset_eq' _ _ _ k e1.symm (by scalar_tac), e1, hi1, hfe, hi,
          show 3 * n.val + 1 = foldEnd s by unfold foldEnd; rw [hn], den_fe1 s (by omega)]
        exact he
      · rw [aset_ne _ _ _ _ e1, hd6]
        by_cases e0 : k = fe.val
        · rw [aset_eq' _ _ _ k e0.symm (by scalar_tac), e0, hfe, hi,
            show 3 * n.val + 1 = foldEnd s by unfold foldEnd; rw [hn], den_fe s (by omega)]
          exact hc
        · rw [aset_ne _ _ _ _ e0]; exact hd5 k (by scalar_tac)
    · rename_i hz1
      rw [spec_ok]
      have hbsz : batchSize s = 3 * n.val + 1 := by
        unfold batchSize foldEnd; rw [hzk, hn]; simp [hz1]
      refine ⟨by rw [hbsz]; scalar_tac, by scalar_tac, fun k hk => ?_⟩
      exact hd5 k (by omega)
  · rintro ⟨D, bs⟩ ⟨hbs, hbs78, hD⟩
    dsimp only at hbs hbs78 hD
    apply spec_bind (batch_inverse_spec D _ bs hbs78 (fun k hk => (hD k (by omega)).1))
    rintro ⟨b, w⟩ ⟨hb1, hb2⟩
    have hfa : ∀ k < batchSize s, fa D k = den s k := fun k hk => (hD k hk).2
    show (if b = true then (do
        let b1 ← reference_shplemini.any_zero w bs
        if b1 = true then ok none else ok (some w)) else ok none) ⦃ _ ⦄
    split
    · rename_i hbt
      have hnz := hb1.mp hbt
      have hw := hb2 hbt
      have hwz : ∀ k < bs.val, fa w k ≠ 0 := fun k hk => by
        show (u256 (w.val[k]!) : F) ≠ 0
        rw [(hw k hk).2]; exact inv_ne_zero (hnz k hk)
      step with any_zero_spec w bs hbs78 (fun k hk => (hw k hk).1) as ⟨b1, hb1'⟩
      have hb1f : b1 = false := by
        cases b1
        · rfl
        · obtain ⟨j, hj, e⟩ := hb1'.mp rfl; exact absurd e (hwz j hj)
      subst hb1f
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [spec_ok]
      refine ⟨⟨fun h => (by cases h), fun ⟨j, hj, e⟩ => ?_⟩, fun w' hw' k hk => ?_⟩
      · exact absurd (by rw [hfa j hj]; exact e) (hnz j (by omega))
      · cases hw'
        have := hw k (by omega)
        rw [hfa k hk] at this
        exact this
    · rename_i hbt
      rw [spec_ok]
      refine ⟨⟨fun _ => ?_, fun _ => by trivial⟩, fun w' hw' => by cases hw'⟩
      by_contra hc
      exact hbt (hb1.mpr fun k hk e => hc ⟨k, by omega, by rw [← hfa k (by omega)]; exact e⟩)

/-! ### Unshifted and shifted scalars -/

/-- Slots `0 .. m` of the scalar array hold the model's scalars. -/
def SDone (s : Scalars) (sc : Array U4 67#usize) (m : ℕ) : Prop :=
  ∀ i < m, RV (sc.val[i]!) (scalar s i)

/-- Slots `0 .. m` of the commitment array hold the model's points. -/
def CDone (s : Scalars) (p : Points) (c : Array Point 67#usize) (m : ℕ) : Prop :=
  ∀ i < m, c.val[i]! = point s p i

theorem U_le (s : Scalars) : U s ≤ 37 := by have := mask_le s; unfold U; omega

theorem S_eq (s : Scalars) : S s + 7 = U s := by unfold S U; omega

theorem unshifted_evaluation_spec (s : Scalars) (proof : reference_transcript.Proof) (k : Usize)
    (hk : k.val < U s) (hzk : s.zk = proof.zk.isSome)
    (he : ∀ j < 41, RV (proof.sumcheck_evaluations.val[j]!) (s.e j))
    (hme : ∀ z, proof.zk = some z → RV z.gemini_masking_eval s.me) :
    reference_shplemini.unshifted_evaluation proof k ⦃ x => RV x (ue s k.val) ⦄ := by
  unfold reference_shplemini.unshifted_evaluation
  split
  · rename_i hn
    have hz : s.zk = false := by rw [hzk, hn]; rfl
    have hk36 : k.val < 36 := by unfold U mask at hk; rw [hz] at hk; simpa using hk
    step as ⟨x, hxe⟩
    rw [idx' _ k.val x (by scalar_tac) hxe, ue, hz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact he k.val (by omega)
  · rename_i z hs
    have hz : s.zk = true := by rw [hzk, hs]; rfl
    split
    · rename_i h0
      have hk0 : k.val = 0 := by rw [h0]; rfl
      rw [spec_ok, ue, hz]
      simp only [↓reduceIte, hk0]
      exact hme z hs
    · rename_i h0
      have hk37 : k.val < 37 := by unfold U mask at hk; rw [hz] at hk; simpa using hk
      have hk0 : k.val ≠ 0 := fun e => h0 (by scalar_tac)
      step as ⟨i, hi⟩
      step as ⟨x, hxe⟩
      rw [idx' _ i.val x (by scalar_tac) hxe, ue, hz]
      simp only [↓reduceIte, hk0]
      rw [← hi]
      exact he i.val (by omega)

/-- The unshifted batched evaluation. -/
noncomputable def bU (s : Scalars) : F := ∑ k ∈ Finset.range (U s), ue s k * s.rho ^ k

theorem unshifted_terms_spec (s : Scalars) (sc : Array U4 67#usize)
    (proof : reference_transcript.Proof) (rho usn : U4) (unshifted : Usize)
    (hU : unshifted.val = U s) (hrho : RV rho s.rho) (husn : RV usn (-us s))
    (hzk : s.zk = proof.zk.isSome)
    (he : ∀ j < 41, RV (proof.sumcheck_evaluations.val[j]!) (s.e j))
    (hme : ∀ z, proof.zk = some z → RV z.gemini_masking_eval s.me)
    (h0 : RV (sc.val[0]!) 1) :
    reference_shplemini.unshifted_terms sc proof rho usn unshifted ⦃ res =>
      RV res.1.1 (bU s) ∧ RV res.1.2 (s.rho ^ U s) ∧
      ∀ i < U s + 1, RV (res.2.val[i]!) (if i = 0 then 1 else -us s * s.rho ^ (i - 1)) ⦄ := by
  unfold reference_shplemini.unshifted_terms reference_shplemini.unshifted_terms_loop
  step with one_RV as ⟨o, ho⟩
  step with zero_RV as ⟨z, hz⟩
  have hU37 := U_le s
  apply spec_bind (Pₘ := fun st => RV st.2.2 (bU s) ∧ RV st.2.1 (s.rho ^ U s) ∧
      ∀ i < U s + 1, RV (st.1.val[i]!) (if i = 0 then 1 else -us s * s.rho ^ (i - 1)))
  · apply loop.spec_decr_nat (measure := fun st => U s - st.2.2.2.val)
      (inv := fun st => st.2.2.2.val ≤ U s ∧ RV st.2.1 (s.rho ^ st.2.2.2.val) ∧
        RV st.2.2.1 (∑ k ∈ Finset.range st.2.2.2.val, ue s k * s.rho ^ k) ∧
        ∀ i < st.2.2.2.val + 1,
          RV (st.1.val[i]!) (if i = 0 then 1 else -us s * s.rho ^ (i - 1)))
    · rintro ⟨a, bc, be, k⟩ ⟨hk, hbc, hbe, ha⟩
      unfold reference_shplemini.unshifted_terms_loop.body
      dsimp only at hk hbc hbe ha ⊢
      split
      · have hkU : k.val < U s := by scalar_tac
        step with mul_RV usn bc _ _ husn.2 hbc.2 as ⟨m, hm⟩
        step as ⟨i, hi⟩
        step as ⟨a1, ha1⟩
        step with unshifted_evaluation_spec s proof k hkU hzk he hme as ⟨x, hx⟩
        step with mul_RV x bc _ _ hx.2 hbc.2 as ⟨y, hy⟩
        step with add_RV be y _ _ hbe hy as ⟨be1, hbe1⟩
        step with mul_RV bc rho _ _ hbc.2 hrho.2 as ⟨bc1, hbc1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by omega, ⟨hbc1.1, ?_⟩, ⟨hbe1.1, ?_⟩, fun j hj => ?_, by omega⟩
        · rw [hbc1.2, hk1, pow_succ]
        · rw [hbe1.2, hk1, Finset.sum_range_succ]
        · rw [ha1]
          by_cases e : j = i.val
          · rw [aset_eq' _ _ _ j e.symm (by scalar_tac), ite_eq_right (by omega),
              show j - 1 = k.val by omega]
            exact hm
          · rw [aset_ne _ _ _ _ e]; exact ha j (by omega)
      · have : k.val = U s := by scalar_tac
        rw [spec_ok]
        rw [this] at hbc hbe ha
        exact ⟨hbe, hbc, ha⟩
    · dsimp only
      refine ⟨by simp, ⟨ho.1, by rw [ho.2]; simp⟩, ⟨hz.1, by rw [hz.2]; simp⟩, fun j hj => ?_⟩
      have : j = 0 := by simp at hj; omega
      subst this
      simpa using h0
  · rintro ⟨a, bc, be⟩ ⟨hbe, hbc, ha⟩
    exact (spec_ok _).2 ⟨hbe, hbc, ha⟩

theorem shifted_terms_spec (s : Scalars) (sc : Array U4 67#usize)
    (proof : reference_transcript.Proof) (rho ssn : U4) (start : Usize) (bat : U4 × U4)
    (hstart : start.val = S s) (hrho : RV rho s.rho) (hssn : RV ssn (-ss s))
    (he : ∀ j < 41, RV (proof.sumcheck_evaluations.val[j]!) (s.e j))
    (hb1 : RV bat.1 (bU s)) (hb2 : RV bat.2 (s.rho ^ U s))
    (hsc : ∀ i < U s + 1, RV (sc.val[i]!) (if i = 0 then 1 else -us s * s.rho ^ (i - 1))) :
    reference_shplemini.shifted_terms sc proof rho ssn start bat ⦃ res =>
      RV res.1 (batched s) ∧ SDone s res.2 (U s + 1) ⦄ := by
  unfold reference_shplemini.shifted_terms reference_shplemini.shifted_terms_loop
  obtain ⟨b1, b2⟩ := bat
  dsimp only at hb1 hb2 ⊢
  have hU37 := U_le s
  have hSU := S_eq s
  have hS1 : 1 ≤ S s := by unfold S; omega
  apply loop.spec_decr_nat (measure := fun st => 5 - st.2.2.2.val)
    (inv := fun st => st.2.2.2.val ≤ 5 ∧
      RV st.2.1 (bU s + ∑ k ∈ Finset.range st.2.2.2.val, s.e (36 + k) * s.rho ^ (U s + k)) ∧
      RV st.2.2.1 (s.rho ^ (U s + st.2.2.2.val)) ∧
      ∀ i < U s + 1, RV (st.1.val[i]!) (if i = 0 then 1
        else if S s ≤ i ∧ i < S s + st.2.2.2.val then
          -us s * s.rho ^ (i - 1) + -ss s * s.rho ^ (U s + (i - S s))
        else -us s * s.rho ^ (i - 1)))
  · rintro ⟨a, be, bc, k⟩ ⟨hk, hbe, hbc, ha⟩
    unfold reference_shplemini.shifted_terms_loop.body
    simp only [reference_shplemini.NUMBER_TO_BE_SHIFTED, reference_shplemini.NUMBER_UNSHIFTED]
    dsimp only at hk hbe hbc ha ⊢
    split
    · have hk5 : k.val < 5 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨x, hxe⟩
      have hx := ha i.val (by omega)
      rw [← idx' a i.val x (by scalar_tac) hxe, ite_eq_right (by omega),
        ite_eq_right (by omega)] at hx
      step with mul_RV ssn bc _ _ hssn.2 hbc.2 as ⟨m, hm⟩
      step with add_RV x m _ _ hx hm as ⟨y, hy⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      step as ⟨w, hwe⟩
      have hw := he i1.val (by omega)
      rw [← idx' _ i1.val w (by scalar_tac) hwe] at hw
      step with mul_RV w bc _ _ hw.2 hbc.2 as ⟨u, hu⟩
      step with add_RV be u _ _ hbe hu as ⟨be1, hbe1⟩
      step with mul_RV bc rho _ _ hbc.2 hrho.2 as ⟨bc1, hbc1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ⟨hbe1.1, ?_⟩, ⟨hbc1.1, ?_⟩, fun j hj => ?_, by omega⟩
      · rw [hbe1.2, hk1, Finset.sum_range_succ, hi1]; ring
      · rw [hbc1.2, hk1, ← add_assoc, pow_succ]
      · rw [ha1]
        by_cases e : j = i.val
        · rw [aset_eq' _ _ _ j e.symm (by scalar_tac), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          refine ⟨hy.1, ?_⟩
          rw [hy.2, e, show U s + (i.val - S s) = U s + k.val by omega]
        · rw [aset_ne _ _ _ _ e]
          have := ha j hj
          by_cases j0 : j = 0
          · subst j0; simpa using this
          · rw [ite_eq_right j0] at this ⊢
            by_cases hin : S s ≤ j ∧ j < S s + k.val
            · rw [ite_eq_left hin] at this; rw [ite_eq_left (by omega)]; exact this
            · rw [ite_eq_right hin] at this; rw [ite_eq_right (by omega)]; exact this
    · have : k.val = 5 := by scalar_tac
      rw [spec_ok]
      rw [this] at hbe ha
      refine ⟨⟨hbe.1, by rw [hbe.2, batched, bU]⟩, fun j hj => ?_⟩
      have := ha j hj
      by_cases j0 : j = 0
      · subst j0; rw [scalar_zero]; simpa using this
      · rw [ite_eq_right j0] at this
        rw [scalar_low s j (by omega) (by omega)]
        exact this
  · dsimp only
    refine ⟨by simp, by simpa using hb1, by simpa using hb2, fun j hj => ?_⟩
    have := hsc j hj
    by_cases j0 : j = 0
    · subst j0; simpa using this
    · rw [ite_eq_right j0] at this ⊢
      rw [ite_eq_right (by intro h; simp at h; omega)]
      exact this

/-! ### Commitments -/

/-- `w1, w2, w3, w4, z_perm, lookup_inverses, lookup_read_counts, lookup_read_tags`. -/
def witPoint (proof : reference_transcript.Proof) (j : ℕ) : Point :=
  if j = 0 then proof.w1 else if j = 1 then proof.w2 else if j = 2 then proof.w3
  else if j = 3 then proof.w4 else if j = 4 then proof.z_perm
  else if j = 5 then proof.lookup_inverses else if j = 6 then proof.lookup_read_counts
  else proof.lookup_read_tags

theorem cdone_set (s : Scalars) (p : Points) (c : Array Point 67#usize) (m : ℕ) (i : Usize)
    (x : Point) (hi : i.val = m) (hm : m < 67) (hc : CDone s p c m) (hx : x = point s p m) :
    CDone s p (c.set i x) (m + 1) := by
  intro k hk
  by_cases e : k = m
  · rw [aset_eq' _ _ _ k (by omega) (by simp; omega), hx, e]
  · rw [aset_ne _ _ _ _ (by omega)]; exact hc k (by omega)

theorem sdone_set (s : Scalars) (sc : Array U4 67#usize) (m : ℕ) (i : Usize) (x : U4)
    (hi : i.val = m) (hm : m < 67) (hc : SDone s sc m) (hx : RV x (scalar s m)) :
    SDone s (sc.set i x) (m + 1) := by
  intro k hk
  by_cases e : k = m
  · rw [aset_eq' _ _ _ k (by omega) (by simp; omega), e]; exact hx
  · rw [aset_ne _ _ _ _ (by omega)]; exact hc k (by omega)

theorem key_commitments_spec (s : Scalars) (p : Points) (c : Array Point 67#usize)
    (vk : reference_shplemini.VerificationKey) (start : Usize) (hstart : start.val = 1 + mask s)
    (hvk : ∀ i < 28, vk.commitments.val[i]! = p.vk i) (hc : CDone s p c (1 + mask s)) :
    reference_shplemini.key_commitments c vk start ⦃ c' => CDone s p c' (S s) ⦄ := by
  unfold reference_shplemini.key_commitments reference_shplemini.key_commitments_loop
  have hm := mask_le s
  apply loop.spec_decr_nat (measure := fun st => 28 - st.2.val)
    (inv := fun st => st.2.val ≤ 28 ∧ CDone s p st.1 (1 + mask s + st.2.val))
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold reference_shplemini.key_commitments_loop.body
    simp only [reference_shplemini.NUMBER_OF_PRECOMPUTED_ENTITIES]
    dsimp only at hi ha ⊢
    split
    · have hi28 : i.val < 28 := by scalar_tac
      step as ⟨x, hxe⟩
      step as ⟨i1, hi1⟩
      step as ⟨a1, ha1⟩
      step as ⟨i2, hi2⟩
      have H : CDone s p a1 (1 + mask s + i2.val) := by
        rw [ha1, show 1 + mask s + i2.val = (1 + mask s + i.val) + 1 by omega]
        refine cdone_set s p a _ i1 x (by omega) (by omega) ha ?_
        rw [idx' _ i.val x (by scalar_tac) hxe, hvk i.val hi28, point_vk s p i.val hi28]
      exact ⟨by omega, H, by omega⟩
    · have h28 : i.val = 28 := by scalar_tac
      rw [spec_ok]
      have H : CDone s p a (S s) := by rw [h28] at ha; unfold S; exact ha
      exact H
  · exact ⟨by simp, by simpa using hc⟩

theorem entity_commitments_spec (s : Scalars) (p : Points) (c : Array Point 67#usize)
    (proof : reference_transcript.Proof) (vk : reference_shplemini.VerificationKey)
    (masking : Usize) (hmask : masking.val = mask s) (hzk : s.zk = proof.zk.isSome)
    (hmp : ∀ z, proof.zk = some z → z.gemini_masking_poly = p.mask)
    (hvk : ∀ i < 28, vk.commitments.val[i]! = p.vk i) (hw : ∀ j < 8, p.wit j = witPoint proof j)
    (hc : CDone s p c 1) :
    reference_shplemini.entity_commitments c proof vk masking ⦃ c' =>
      CDone s p c' (U s + 1) ⦄ := by
  unfold reference_shplemini.entity_commitments
  have hm := mask_le s
  have hSU := S_eq s
  have hU37 := U_le s
  have hW : ∀ j < 8, witPoint proof j = point s p (S s + j) := fun j hj => by
    rw [point_wit s p j hj, hw j hj]
  apply spec_bind (Pₘ := fun c1 => CDone s p c1 (1 + mask s))
  · split
    · rename_i hn
      have hz : s.zk = false := by rw [hzk, hn]; rfl
      rw [spec_ok]
      have : mask s = 0 := by unfold mask; rw [hz]; rfl
      rw [this]; exact hc
    · rename_i z hs
      have hz : s.zk = true := by rw [hzk, hs]; rfl
      step as ⟨c1, hc1⟩
      have : mask s = 1 := by unfold mask; rw [hz]; rfl
      rw [this, hc1]
      exact cdone_set s p c 1 1#usize _ rfl (by omega) hc
        (by rw [point_mask s p hz, hmp z hs])
  · intro c1 hc1
    step as ⟨i, hi⟩
    step with key_commitments_spec s p c1 vk i (by omega) hvk hc1 as ⟨c2, hc2⟩
    have hWL : reference_shplemini.WL.val = 28 := by simp [reference_shplemini.WL]
    step as ⟨w, hwv⟩
    have hwS : w.val = S s := by unfold S; omega
    step as ⟨c3, hc3⟩
    have H3 : CDone s p c3 (S s + 1) := by
      rw [hc3]
      exact cdone_set s p c2 (S s) w proof.w1 hwS (by omega) hc2 (hW 0 (by omega))
    step as ⟨i1, hi1⟩
    step as ⟨c4, hc4⟩
    have H4 : CDone s p c4 (S s + 2) := by
      rw [hc4]
      exact cdone_set s p c3 (S s + 1) i1 proof.w2 (by omega) (by omega) H3 (hW 1 (by omega))
    step as ⟨i2, hi2⟩
    step as ⟨c5, hc5⟩
    have H5 : CDone s p c5 (S s + 3) := by
      rw [hc5]
      exact cdone_set s p c4 (S s + 2) i2 proof.w3 (by omega) (by omega) H4 (hW 2 (by omega))
    step as ⟨i3, hi3⟩
    step as ⟨c6, hc6⟩
    have H6 : CDone s p c6 (S s + 4) := by
      rw [hc6]
      exact cdone_set s p c5 (S s + 3) i3 proof.w4 (by omega) (by omega) H5 (hW 3 (by omega))
    step as ⟨i4, hi4⟩
    step as ⟨c7, hc7⟩
    have H7 : CDone s p c7 (S s + 5) := by
      rw [hc7]
      exact cdone_set s p c6 (S s + 4) i4 proof.z_perm (by omega) (by omega) H6
        (hW 4 (by omega))
    step as ⟨i5, hi5⟩
    step as ⟨c8, hc8⟩
    have H8 : CDone s p c8 (S s + 6) := by
      rw [hc8]
      exact cdone_set s p c7 (S s + 5) i5 proof.lookup_inverses (by omega) (by omega) H7
        (hW 5 (by omega))
    step as ⟨i6, hi6⟩
    step as ⟨c9, hc9⟩
    have H9 : CDone s p c9 (S s + 7) := by
      rw [hc9]
      exact cdone_set s p c8 (S s + 6) i6 proof.lookup_read_counts (by omega) (by omega) H8
        (hW 6 (by omega))
    step as ⟨i7, hi7⟩
    step as ⟨c10, hc10⟩
    have H10 : CDone s p c10 (S s + 8) := by
      rw [hc10]
      exact cdone_set s p c9 (S s + 7) i7 proof.lookup_read_tags (by omega) (by omega) H9
        (hW 7 (by omega))
    intro k hk
    exact H10 k (by omega)

/-! ### Fold evaluations and fold terms -/

theorem compute_fold_pos_spec (s : Scalars) (u gem q : Array U4 25#usize)
    (inv : Array U4 78#usize) (be : U4) (n : Usize) (hn : s.n = n.val) (h25 : n.val ≤ 25)
    (hu : ∀ k < 25, RV (u.val[k]!) (s.u k)) (ha : ∀ k < 25, RV (gem.val[k]!) (s.a k))
    (hq : ∀ i < n.val, RV (q.val[i]!) (sq s i))
    (hinv : ∀ i < n.val, RV (inv.val[3 + i]!) (di s (3 + i))) (hbe : RV be (batched s)) :
    reference_shplemini.compute_fold_pos_evaluations u be gem q inv n ⦃ fp =>
      ∀ i < n.val, RV (fp.val[i]!) (acc s i) ⦄ := by
  unfold reference_shplemini.compute_fold_pos_evaluations
    reference_shplemini.compute_fold_pos_evaluations_loop
  step with one_RV as ⟨o, ho⟩
  step with two_RV as ⟨t, ht⟩
  step with zero_RV as ⟨z, hz⟩
  apply loop.spec_decr_nat (measure := fun st => st.2.2.val)
    (inv := fun st => st.2.2.val ≤ n.val ∧ RV st.1 (acc s st.2.2.val) ∧
      ∀ k, st.2.2.val ≤ k → k < n.val → RV (st.2.1.val[k]!) (acc s k))
  · rintro ⟨ac, fp, i⟩ ⟨hin, hac, hfp⟩
    unfold reference_shplemini.compute_fold_pos_evaluations_loop.body
    dsimp only at hin hac hfp ⊢
    split
    · have hi0 : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hi1n : i1.val < n.val := by omega
      step as ⟨cp, hcpe⟩
      have hcp := hq i1.val hi1n
      rw [← idx' _ i1.val cp (by scalar_tac) hcpe] at hcp
      step as ⟨uu, huue⟩
      have huu := hu i1.val (by omega)
      rw [← idx' _ i1.val uu (by scalar_tac) huue] at huu
      step with mul_RV cp ac _ _ hcp.2 hac.2 as ⟨u1, hu1⟩
      step with mul_RV u1 t _ _ hu1.2 ht.2 as ⟨u2, hu2⟩
      step as ⟨u3, hu3e⟩
      have hu3 := ha i1.val (by omega)
      rw [← idx' _ i1.val u3 (by scalar_tac) hu3e] at hu3
      step with sub_RV o uu _ _ ho huu as ⟨u4, hu4⟩
      step with mul_RV cp u4 _ _ hcp.2 hu4.2 as ⟨u5, hu5⟩
      step with sub_RV u5 uu _ _ hu5 huu as ⟨u6, hu6⟩
      step with mul_RV u3 u6 _ _ hu3.2 hu6.2 as ⟨u7, hu7⟩
      step with sub_RV u2 u7 _ _ hu2 hu7 as ⟨rd, hrd⟩
      step as ⟨i2, hi2⟩
      step as ⟨u8, hu8e⟩
      have e8 : inv.val[3 + i1.val]! = u8 := by
        rw [idx' _ i2.val u8 (by scalar_tac) hu8e, hi2]
      have hu8 := hinv i1.val hi1n
      rw [e8] at hu8
      step with mul_RV rd u8 _ _ hrd.2 hu8.2 as ⟨ac1, hac1⟩
      step as ⟨fp1, hfp1⟩
      have hval : acc s i1.val = (sq s i1.val * acc s i.val * 2 -
          s.a i1.val * (sq s i1.val * (1 - s.u i1.val) - s.u i1.val)) * di s (3 + i1.val) := by
        rw [acc_lt s i1.val (by omega), show i1.val + 1 = i.val by omega]
      have hac1' : RV ac1 (acc s i1.val) := ⟨hac1.1, by rw [hac1.2, hval]⟩
      have H : ∀ k, i1.val ≤ k → k < n.val → RV (fp1.val[k]!) (acc s k) := by
        intro k hk hkn
        rw [hfp1]
        by_cases e : k = i1.val
        · rw [aset_eq' _ _ _ k e.symm (by simp; omega), e]; exact hac1'
        · rw [aset_ne _ _ _ _ e]; exact hfp k (by omega) hkn
      exact ⟨by omega, hac1', H, by omega⟩
    · have : i.val = 0 := by scalar_tac
      rw [spec_ok]
      dsimp only
      intro k hk
      exact hfp k (by omega) hk
  · dsimp only
    refine ⟨le_refl _, ⟨hbe.1, by rw [hbe.2, acc_ge s n.val (by omega)]⟩,
      fun k hk hkn => by omega⟩

theorem fold_terms_spec (s : Scalars) (p : Points) (claim : reference_shplemini.BatchOpeningClaim)
    (proof : reference_transcript.Proof) (tp : reference_transcript.Transcript)
    (inv : Array U4 78#usize) (fp : Array U4 25#usize) (ct : U4) (n unshifted : Usize)
    (hn : s.n = n.val) (h1 : 1 ≤ n.val) (h25 : n.val ≤ 25) (hU : unshifted.val = U s)
    (hnu : RV tp.shplonk_nu s.nu) (hinv : ∀ i < 3 * n.val + 1, RV (inv.val[i]!) (di s i))
    (hfp : ∀ i < n.val, RV (fp.val[i]!) (acc s i))
    (ha : ∀ k < 25, RV (proof.gemini_a_evaluations.val[k]!) (s.a k))
    (hfold : ∀ i < 24, proof.gemini_fold_comms.val[i]! = p.fold i) (hct : RV ct (ct0 s))
    (hS : SDone s claim.scalars (U s + 1)) (hC : CDone s p claim.commitments (U s + 1)) :
    reference_shplemini.fold_terms claim proof tp inv fp ct n unshifted ⦃ res =>
      RV res.1.1 (ctFold s) ∧ RV res.1.2 (s.nu ^ (2 * s.n)) ∧
      SDone s res.2.scalars (U s + s.n) ∧ CDone s p res.2.commitments (U s + s.n) ⦄ := by
  unfold reference_shplemini.fold_terms reference_shplemini.fold_terms_loop
  have hU37 := U_le s
  step with mul_RV tp.shplonk_nu tp.shplonk_nu _ _ hnu.2 hnu.2 as ⟨b0, hb0⟩
  apply spec_bind (Pₘ := fun st => RV st.2.1 (ctFold s) ∧ RV st.2.2 (s.nu ^ (2 * s.n)) ∧
      SDone s st.1.scalars (U s + s.n) ∧ CDone s p st.1.commitments (U s + s.n))
  · apply loop.spec_decr_nat (measure := fun st => n.val - st.2.2.2.val)
      (inv := fun st => st.2.2.2.val + 1 ≤ n.val ∧
        RV st.2.1 (ct0 s + ∑ j ∈ Finset.range st.2.2.2.val,
          (sfNeg s j * s.a (j + 1) + sfPos s j * acc s (j + 1))) ∧
        RV st.2.2.1 (s.nu ^ (2 * st.2.2.2.val + 2)) ∧
        SDone s st.1.scalars (U s + 1 + st.2.2.2.val) ∧
        CDone s p st.1.commitments (U s + 1 + st.2.2.2.val))
    · rintro ⟨cl, cta, bc, i⟩ ⟨hin, hcta, hbc, hsc, hcc⟩
      unfold reference_shplemini.fold_terms_loop.body
      dsimp only at hin hcta hbc hsc hcc ⊢
      step as ⟨i1, hi1⟩
      split
      · have hi1n : i1.val < n.val := by scalar_tac
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step as ⟨pd, hpde⟩
        have hpd := hinv i4.val (by omega)
        rw [← idx' _ i4.val pd (by scalar_tac) hpde] at hpd
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step as ⟨nd, hnde⟩
        have hnd := hinv i6.val (by omega)
        rw [← idx' _ i6.val nd (by scalar_tac) hnde] at hnd
        step with mul_RV bc pd _ _ hbc.2 hpd.2 as ⟨sfp, hsfp⟩
        step with mul_RV bc tp.shplonk_nu _ _ hbc.2 hnu.2 as ⟨u, hu⟩
        step with mul_RV u nd _ _ hu.2 hnd.2 as ⟨sfn, hsfn⟩
        step with neg_RV sfn _ hsfn as ⟨u1, hu1⟩
        step with neg_RV sfp _ hsfp as ⟨u2, hu2⟩
        step with add_RV u1 u2 _ _ hu1 hu2 as ⟨u3, hu3⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        step as ⟨a, hae⟩
        step as ⟨u4, hu4e⟩
        have hu4 := ha i1.val (by omega)
        rw [← idx' _ i1.val u4 (by scalar_tac) hu4e] at hu4
        step with mul_RV sfn u4 _ _ hsfn.2 hu4.2 as ⟨ac, hac⟩
        step as ⟨u5, hu5e⟩
        have hu5 := hfp i1.val hi1n
        rw [← idx' _ i1.val u5 (by scalar_tac) hu5e] at hu5
        step with mul_RV sfp u5 _ _ hsfp.2 hu5.2 as ⟨u6, hu6⟩
        step with add_RV ac u6 _ _ hac hu6 as ⟨ac1, hac1⟩
        step with add_RV cta ac1 _ _ hcta hac1 as ⟨cta1, hcta1⟩
        step with mul_RV u tp.shplonk_nu _ _ hu.2 hnu.2 as ⟨bc1, hbc1⟩
        step as ⟨fc, hfce⟩
        step as ⟨i9, hi9⟩
        step as ⟨a2, ha2⟩
        have e4 : i4.val = 3 + s.n + 2 * i.val := by omega
        have e6 : i6.val = 3 + s.n + 2 * i.val + 1 := by omega
        have eP : s.nu ^ (2 * i.val + 2) * di s i4.val = sfPos s i.val := by
          rw [sfPos, e4]
        have eN : s.nu ^ (2 * i.val + 2) * s.nu * di s i6.val = sfNeg s i.val := by
          rw [sfNeg, e6]
        have Hct : RV cta1 (ct0 s + ∑ j ∈ Finset.range i1.val,
            (sfNeg s j * s.a (j + 1) + sfPos s j * acc s (j + 1))) := by
          refine ⟨hcta1.1, ?_⟩
          rw [hcta1.2, eP, eN, hi1, Finset.sum_range_succ]
          ring
        have Hbc : RV bc1 (s.nu ^ (2 * i1.val + 2)) := by
          refine ⟨hbc1.1, ?_⟩
          rw [hbc1.2, hi1]; ring
        have HS : SDone s a (U s + 1 + i1.val) := by
          rw [hae, show U s + 1 + i1.val = (U s + 1 + i.val) + 1 by omega]
          refine sdone_set s _ _ i8 u3 (by omega) (by omega) hsc ⟨hu3.1, ?_⟩
          rw [scalar_fold s i.val (by omega), hu3.2, eP, eN, foldScalar]
        have HC : CDone s p a2 (U s + 1 + i1.val) := by
          rw [ha2, show U s + 1 + i1.val = (U s + 1 + i.val) + 1 by omega]
          refine cdone_set s p _ _ i9 fc (by omega) (by omega) hcc ?_
          rw [point_fold s p i.val (by omega), idx' _ i.val fc (by scalar_tac) hfce,
            hfold i.val (by omega)]
        exact ⟨by omega, Hct, Hbc, HS, HC, by omega⟩
      · have : i1.val = n.val := by scalar_tac
        rw [spec_ok]
        dsimp only
        refine ⟨⟨hcta.1, ?_⟩, ⟨hbc.1, ?_⟩, ?_, ?_⟩
        · rw [hcta.2, ctFold, hn, show n.val - 1 = i.val by omega]
        · rw [hbc.2, hn]; congr 1; omega
        · rw [show U s + s.n = U s + 1 + i.val by omega]; exact hsc
        · rw [show U s + s.n = U s + 1 + i.val by omega]; exact hcc
    · dsimp only
      refine ⟨by scalar_tac, ⟨hct.1, by rw [hct.2]; simp⟩, ⟨hb0.1, by rw [hb0.2]; simp [pow_two]⟩,
        by simpa using hS, by simpa using hC⟩
  · rintro ⟨cl, cta, bc⟩ ⟨h1', h2', h3', h4'⟩
    exact (spec_ok _).2 ⟨h1', h2', h3', h4'⟩

end Shplemini
