import FieldProof.ConsistencyRef
/-! Specs of the first two loops of `evals_consistency` in `src/reference_consistency.rs`, which
fill the Lagrange coefficients and the denominators. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency

open Claims (U4)
open Sumcheck (F mul_mod_F add_mod_F sub_mod_F one_F get_set_eq get_set_ne)

/-- Entry `k` of an array of library integers, in the field. -/
def fa {n : Usize} (a : Array U4 n) (k : ℕ) : F := (u256 (a.val[k]!) : F)

/-- Every entry of `a` below index `m` is below `r`. -/
def Red {n : Usize} (a : Array U4 n) (m : ℕ) : Prop := ∀ k < m, u256 (a.val[k]!) < r

theorem giN_lt : giN < r := by unfold giN r; norm_num

/-- The reference `GENERATOR_INVERSE` holds `g^-1`. -/
theorem ref_gi_spec :
    reference_consistency.GENERATOR_INVERSE ⦃ z => u256 z < r ∧ (u256 z : F) = gi ⦄ := by
  unfold reference_consistency.GENERATOR_INVERSE
  apply spec_mono (Library.from_words_spec _)
  intro z hz
  have e : u256 z = giN := by
    rw [Claims.u256_of_words z _ hz]
    simp [Finset.sum_range_succ, giN]
  rw [e]
  exact ⟨giN_lt, rfl⟩

/-- Below the first new entry, round `k + 1` keeps the coefficients of round `k`. -/
theorem lam_lt (u : ℕ → F) {k i : ℕ} (hi : i < 1 + 9 * k) : lam u (k + 1) i = lam u k i := by
  unfold lam
  by_cases h0 : i = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left (by omega), ite_eq_left (by omega)]

/-- After `k` rounds, every coefficient from `1 + 9k` on is zero. -/
theorem lam_ge (u : ℕ → F) {k i : ℕ} (hi : 1 + 9 * k ≤ i) : lam u k i = 0 := by
  unfold lam
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The inner loop of the first loop fills `u_k^j` at `base + j` for `j < 9`. -/
theorem lagrange_inner_spec (u : Array U4 25#usize) (k base : Usize) (hk : k.val < 25)
    (hb : base.val = 1 + 9 * k.val) (lag : Array U4 256#usize) (hred : Red lag 256)
    (hlag : ∀ i < 256, fa lag i = if i < base.val + 1 then lam (fa u) (k.val + 1) i else 0) :
    reference_consistency.evals_consistency_loop0_loop0 u lag k base 1#usize ⦃ l => Red l 256 ∧
      ∀ i < 256, fa l i = if i < base.val + 9 then lam (fa u) (k.val + 1) i else 0 ⦄ := by
  unfold reference_consistency.evals_consistency_loop0_loop0
  apply loop.spec_decr_nat (measure := fun s => 9 - s.2.val)
    (inv := fun s => 1 ≤ s.2.val ∧ s.2.val ≤ 9 ∧ Red s.1 256 ∧
      ∀ i < 256, fa s.1 i = if i < base.val + s.2.val then lam (fa u) (k.val + 1) i else 0)
  · rintro ⟨l, idx⟩ ⟨h1, h9, hr, hl⟩
    unfold reference_consistency.evals_consistency_loop0_loop0.body
    simp only [reference_consistency.LIBRA_UNIVARIATES_LENGTH]
    dsimp only at h1 h9 hr hl ⊢
    split
    · have hidx : idx.val < 9 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨y, hye⟩
      step as ⟨w, hwe⟩
      step with mul_mod_F y w as ⟨m, hm, hm'⟩
      step as ⟨a, ha⟩
      step as ⟨idx1, hidx1⟩
      have hiv : i.val = base.val + idx.val := by scalar_tac
      have hi1v : i1.val = i.val - 1 := by scalar_tac
      have hy' : (u256 y : F) = fa l i1.val := by
        rw [hye, fa, getElem!_pos l.val i1.val (by scalar_tac)]
      have hw' : (u256 w : F) = fa u k.val := by
        rw [hwe, fa, getElem!_pos u.val k.val (by scalar_tac)]
      have hl1 : fa l i1.val = fa u k.val ^ (idx.val - 1) := by
        rw [hl _ (by omega), ite_eq_left (by omega), hi1v, hiv, hb,
          show 1 + 9 * k.val + idx.val - 1 = 9 * k.val + (idx.val - 1) + 1 by omega]
        exact lam_step _ (by omega) (by omega)
      have hlam : lam (fa u) (k.val + 1) i.val = fa u k.val ^ idx.val := by
        rw [hiv, hb, show 1 + 9 * k.val + idx.val = 9 * k.val + idx.val + 1 by omega]
        exact lam_step _ (by omega) hidx
      refine ⟨by omega, by omega, fun j hj => ?_, fun j hj => ?_, by omega⟩
      · rw [ha]
        by_cases e : j = i.val
        · subst e; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hm
        · rw [get_set_ne _ _ _ _ e]; exact hr j hj
      · rw [fa, ha]
        by_cases e : j = i.val
        · subst e
          rw [get_set_eq _ _ _ (by scalar_tac), hm', hy', hw', hl1, ite_eq_left (by omega), hlam,
            ← pow_succ, Nat.sub_add_cancel h1]
        · rw [get_set_ne _ _ _ _ e, ← fa, hl j hj]
          by_cases hj2 : j < base.val + idx.val
          · rw [ite_eq_left hj2, ite_eq_left (by omega)]
          · rw [ite_eq_right hj2, ite_eq_right (by omega)]
    · have : idx.val = 9 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hl
      exact ⟨hr, hl⟩
  · refine ⟨by simp, by simp, hred, ?_⟩
    simpa using hlag

/-- The first loop, from a first entry of one and zeros, gives develop's coefficients `lam`, every entry below `r`. -/
theorem lagrange_spec (u : Array U4 25#usize) (n : Usize) (hn : n.val ≤ 25) (o z : U4)
    (ho : u256 o < r) (ho' : (u256 o : F) = 1) (hz : u256 z = 0) (l0 : Array U4 256#usize)
    (hl0 : l0 = (Array.repeat 256#usize z).set 0#usize o) :
    reference_consistency.evals_consistency_loop0 u n o l0 0#usize ⦃ l => Red l 256 ∧
      ∀ i < 256, fa l i = lam (fa u) n.val i ⦄ := by
  unfold reference_consistency.evals_consistency_loop0
  apply loop.spec_decr_nat (measure := fun s => n.val - s.2.val)
    (inv := fun s => s.2.val ≤ n.val ∧ Red s.1 256 ∧ ∀ i < 256, fa s.1 i = lam (fa u) s.2.val i)
  · rintro ⟨l, k⟩ ⟨hk, hr, hl⟩
    unfold reference_consistency.evals_consistency_loop0.body
    simp only [reference_consistency.LIBRA_UNIVARIATES_LENGTH,
      reference_sumcheck.CONST_PROOF_SIZE_LOG_N]
    dsimp only at hk hr hl ⊢
    split
    · split
      · have hk25 : k.val < 25 := by scalar_tac
        step as ⟨i, hi⟩
        step as ⟨base, hbase⟩
        step as ⟨a, ha⟩
        have hbv : base.val = 1 + 9 * k.val := by scalar_tac
        have hra : Red a 256 := fun j hj => by
          rw [ha]
          by_cases e : j = base.val
          · subst e; rw [get_set_eq _ _ _ (by scalar_tac)]; exact ho
          · rw [get_set_ne _ _ _ _ e]; exact hr j hj
        have hla : ∀ j < 256, fa a j =
            if j < base.val + 1 then lam (fa u) (k.val + 1) j else 0 := by
          intro j hj
          rw [fa, ha]
          by_cases e : j = base.val
          · subst e
            have hL : lam (fa u) (k.val + 1) (9 * k.val + 0 + 1) = fa u k.val ^ 0 :=
              lam_step (fa u) (n := k.val + 1) (k := k.val) (j := 0) (by omega) (by omega)
            rw [get_set_eq _ _ _ (by scalar_tac), ho', ite_eq_left (by omega), hbv,
              show 1 + 9 * k.val = 9 * k.val + 0 + 1 by omega, hL, pow_zero]
          · rw [get_set_ne _ _ _ _ e, ← fa, hl j hj]
            by_cases hj2 : j < base.val
            · rw [ite_eq_left (by omega), lam_lt _ (by omega)]
            · rw [ite_eq_right (by omega), lam_ge _ (by omega)]
        step with lagrange_inner_spec u k base hk25 hbv a hra hla as ⟨l1, hr1, hl1⟩
        step as ⟨k1, hk1⟩
        refine ⟨by scalar_tac, hr1, fun j hj => ?_, by scalar_tac⟩
        rw [hl1 j hj, hk1]
        by_cases hj2 : j < base.val + 9
        · rw [ite_eq_left hj2]
        · rw [ite_eq_right hj2, lam_ge _ (by omega)]
      · have : k.val = n.val := by scalar_tac
        simp only [spec_ok]
        rw [this] at hl
        exact ⟨hr, hl⟩
    · have : k.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hl
      exact ⟨hr, hl⟩
  · have e0 : ((Array.repeat 256#usize z).set 0#usize o).val[0]! = o :=
      get_set_eq _ _ _ (by simp)
    have en : ∀ j < 256, j ≠ 0 → ((Array.repeat 256#usize z).set 0#usize o).val[j]! = z := by
      intro j hj e
      rw [get_set_ne _ _ _ _ (by simpa using e), Array.repeat_val]
      rw [getElem!_pos _ j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
    dsimp only
    refine ⟨by simp, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hl0]
      by_cases e : j = 0
      · subst e; rw [e0]; exact ho
      · rw [en j hj e, hz]; unfold r; norm_num
    · rw [fa, hl0]
      by_cases e : j = 0
      · subst e; rw [e0, ho']; simp [lam]
      · rw [en j hj e, hz, lam_ge _ (by simp; omega)]
        simp

/-- The second loop gives `d_i = g^-i x - 1`, every entry below `r`. -/
theorem denominators_spec (x o z g1 : U4) (ho : u256 o < r) (ho' : (u256 o : F) = 1)
    (hg1 : u256 g1 < r) (hg1' : (u256 g1 : F) = gi) :
    reference_consistency.evals_consistency_loop1 x o g1 o (Array.repeat 256#usize z) 0#usize ⦃ d => Red d 256 ∧
      ∀ i < 256, fa d i = den (u256 x) i ⦄ := by
  unfold reference_consistency.evals_consistency_loop1
  apply loop.spec_decr_nat (measure := fun s => 256 - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ 256 ∧ u256 s.1 < r ∧ (u256 s.1 : F) = gi ^ s.2.2.val ∧
      ∀ j < s.2.2.val, u256 (s.2.1.val[j]!) < r ∧ fa s.2.1 j = den (u256 x) j)
  · rintro ⟨rp, d, i⟩ ⟨hi, hrp, hrp', hd⟩
    unfold reference_consistency.evals_consistency_loop1.body
    simp only [reference_consistency.SUBGROUP_SIZE]
    dsimp only at hi hrp hrp' hd ⊢
    split
    · step with mul_mod_F rp x as ⟨m, hm, hm'⟩
      step with sub_mod_F m o hm ho as ⟨s, hs, hs'⟩
      step as ⟨a, ha⟩
      step with mul_mod_F rp g1 as ⟨rp1, hrp1, hrp1'⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, hrp1, by rw [hrp1', hrp', hg1', hi1, pow_succ], ?_, by scalar_tac⟩
      intro j hj
      rw [fa, ha]
      by_cases e : j = i.val
      · subst e
        rw [get_set_eq _ _ _ (by scalar_tac), hs', hm', hrp', ho', den]
        exact ⟨hs, rfl⟩
      · rw [get_set_ne _ _ _ _ e, ← fa]
        exact hd j (by scalar_tac)
    · have : i.val = 256 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hd
      exact ⟨fun j hj => (hd j hj).1, fun j hj => (hd j hj).2⟩
  · exact ⟨by simp, ho, by simp [ho'], fun j hj => by simp at hj⟩

end Consistency
