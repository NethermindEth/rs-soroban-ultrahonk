import FieldProof.ShpleminiCoreFold
/-! The filter of zero scalars and the MSM call of `ultrahonk_core::shplemini`, on a `HostLog`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- The kept terms among the first `i` slots. -/
noncomputable def kept (s : Scalars) (p : Points) (i : ℕ) : List (Point × F) :=
  ((List.range i).map fun k => (point s p k, scalar s k)).filter fun t => decide (t.2 ≠ 0)

theorem kept_succ (s : Scalars) (p : Points) (i : ℕ) : kept s p (i + 1) =
    kept s p i ++ if scalar s i = 0 then [] else [(point s p i, scalar s i)] := by
  unfold kept
  rw [List.range_succ, List.map_append, List.filter_append]
  congr 1
  by_cases h : scalar s i = 0 <;> simp [h]

theorem kept_len (s : Scalars) (p : Points) (i : ℕ) : (kept s p i).length ≤ i := by
  unfold kept
  refine (List.length_filter_le _ _).trans ?_
  simp

theorem kept_msm (s : Scalars) (p : Points) : kept s p (msmSize s) = msmTerms s p := rfl

/-- `pts` and `sc` start with the terms of `L`. -/
def Holds (L : List (Point × F)) (pts : List Point) (sc : List A9) : Prop :=
  ∀ (k : ℕ) (t : Point × F), L[k]? = some t → pts[k]! = t.1 ∧ PV (sc[k]!) t.2

theorem nonzero_v (s : Scalars) (p : Points) (c : Claim) (hc : Filled s p c c.len.val)
    (hl : c.len.val ≤ 67) (pts : Array Point 67#usize) (sc : Array A9 67#usize) :
    ultrahonk_core.shplemini.nonzero_terms CI c pts sc ⦃ n pts' sc' =>
      n.val = (kept s p c.len.val).length ∧ Holds (kept s p c.len.val) pts'.val sc'.val ⦄ := by
  unfold ultrahonk_core.shplemini.nonzero_terms ultrahonk_core.shplemini.nonzero_terms_loop
  apply loop.spec_decr_nat (measure := fun x => c.len.val - x.2.2.2.val)
    (inv := fun x => x.2.2.2.val ≤ c.len.val ∧ x.2.2.1.val = (kept s p x.2.2.2.val).length ∧
      Holds (kept s p x.2.2.2.val) x.1.val x.2.1.val)
  · rintro ⟨pts, sc, n, i⟩ ⟨hi, hn, hL⟩
    unfold ultrahonk_core.shplemini.nonzero_terms_loop.body
    dsimp only at hi hn hL ⊢
    have hkl := kept_len s p i.val
    split
    · have hlt : i.val < c.len.val := by scalar_tac
      obtain ⟨hcs, hcp⟩ := hc i.val hlt
      rw [index_ok' c.scalars i (by scalar_tac)]; simp only [bind_ok]
      step with pzero_test_v _ _ hcs as ⟨b, hb⟩
      apply spec_bind (Pₘ := fun (x : Array Point 67#usize × Array A9 67#usize × Usize) =>
        x.2.2.val = (kept s p (i.val + 1)).length ∧
          Holds (kept s p (i.val + 1)) x.1.val x.2.1.val)
      · rw [kept_succ]
        split
        · rename_i h
          rw [ite_eq_left (hb.mp h), List.append_nil]
          exact (spec_ok _).mpr ⟨hn, hL⟩
        · rename_i h
          rw [ite_eq_right (fun e => h (hb.mpr e))]
          rw [index_ok' c.commitments i (by scalar_tac)]; simp only [bind_ok]
          rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
          step with pclone_v _ as ⟨p1, hp1⟩
          rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
          step as ⟨n2, hn2⟩
          refine ⟨by simp; omega, fun k t ht => ?_⟩
          rw [set_get (n := 67#usize) _ n _ _ (by scalar_tac),
            set_get (n := 67#usize) _ n _ _ (by scalar_tac)]
          rw [List.getElem?_append] at ht
          split at ht
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hL k t ht
          · have hk : k = n.val := by
              by_contra hne
              rw [List.getElem?_eq_none (by simp; omega)] at ht
              cases ht
            subst hk
            rw [← hn, Nat.sub_self] at ht
            cases ht
            rw [ite_eq_left rfl, ite_eq_left rfl]
            exact ⟨hcp, by rw [hp1]; exact hcs⟩
      rintro ⟨q1, q2, q3⟩ ⟨h1, h2⟩
      dsimp only at h1 h2 ⊢
      step as ⟨i1, hi1⟩
      rw [hi1]
      exact ⟨by omega, h1, h2, by omega⟩
    · have : i.val = c.len.val := by scalar_tac
      rw [this] at hn hL
      exact (spec_ok _).mpr ⟨hn, hL⟩
  · refine ⟨by simp, by simp [kept], fun k t ht => ?_⟩
    simp [kept] at ht

/-- Slot 0 is always kept: its scalar is 1. -/
theorem kept_pos (s : Scalars) (p : Points) (i : ℕ) (hi : 0 < i) : 0 < (kept s p i).length := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [kept_succ, List.length_append]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · have : scalar s 0 = 1 := by simp [scalar]
      rw [this, ite_eq_right one_ne_zero]
      simp
    · have := ih h
      omega

/-- `MAX_MSM_SIZE` is 67. -/
theorem max_msm_size : ultrahonk_core.shplemini.MAX_MSM_SIZE ⦃ m => m.val = 67 ⦄ := by
  unfold ultrahonk_core.shplemini.MAX_MSM_SIZE ultrahonk_core.types.msm_size
  simp only [global_simps, ite_true]
  step*

/-- `g1_msm` logs the points and the scalars' words, and gives the next point answer. -/
theorem g1_msm_v (log : host_log.HostLog) (hc : log.calls.val.length < Usize.max)
    (hu : log.points_used.val < Usize.max) (L : List (Point × F)) (hL : L.length ≤ 67)
    (h0 : 0 < L.length)
    (P : Slice Point) (S : Slice A9) (hP : P.val.length = L.length)
    (hS : S.val.length = L.length) (h : Holds L P.val S.val) :
    HI.g1_msm log P S ⦃ q log' => ∃ ps ss calls used, ps.val = L.map (·.1) ∧
      ss.val = L.map (fun t => wordsOf t.2) ∧
      calls.val = log.calls.val ++ [host_log.Call.G1Msm ps ss] ∧
      used.val = log.points_used.val + 1 ∧
      q = log.answers.points.val.getD log.points_used.val zeroPoint ∧
      log' = { log with calls := calls, points_used := used } ⦄ := by
  show host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_msm log P S ⦃ _ ⦄
  unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_msm
  have hmax : 67 < Usize.max := by scalar_tac
  have hlP : (Slice.len P).val = L.length := by simpa using hP
  have hlS : (Slice.len S).val = L.length := by simpa using hS
  dsimp only
  step
  step
  step with max_msm_size as ⟨m, hm⟩
  step
  apply spec_bind (Pₘ := fun (x : alloc.vec.Vec (Array U8 64#usize) ×
      alloc.vec.Vec (Array U64 4#usize)) =>
    x.1.val = L.map (·.1) ∧ x.2.val = L.map (fun t => wordsOf t.2))
  · unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_msm_loop
    apply loop.spec_decr_nat (measure := fun x => L.length - x.2.2.val)
      (inv := fun x => x.2.2.val ≤ L.length ∧ x.1.val = (L.take x.2.2.val).map (·.1) ∧
        x.2.1.val = (L.take x.2.2.val).map (fun t => wordsOf t.2))
    · rintro ⟨ps, ss, i⟩ ⟨hi, h1, h2⟩
      unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_msm_loop.body
      dsimp only at hi h1 h2 ⊢
      split
      · rename_i hlt
        have hlt : i.val < L.length := by rw [← hP]; simpa using hlt
        obtain ⟨g1, g2⟩ := h i.val L[i.val] (List.getElem?_eq_getElem hlt)
        have l1 : ps.val.length = i.val := by rw [h1]; simp; omega
        have l2 : ss.val.length = i.val := by rw [h2]; simp; omega
        step as ⟨b, hb⟩
        step with alloc.vec.Vec.push_spec ps b (by omega) as ⟨ps1, hps1⟩
        step as ⟨x, hx⟩
        have hb' : b = L[i.val].1 := by
          rw [hb, ← g1, getElem!_pos P.val i.val (by omega)]
        have hx' : PV x L[i.val].2 := by
          rw [hx, ← getElem!_pos S.val i.val (by omega)]; exact g2
        step with to_words_v x _ hx' as ⟨a, ha⟩
        step with alloc.vec.Vec.push_spec ss a (by omega) as ⟨ss1, hss1⟩
        step as ⟨i2, hi2⟩
        have ht : L.take i2.val = L.take i.val ++ [L[i.val]] := by
          rw [hi2, List.take_succ_eq_append_getElem hlt]
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hps1, h1, ht, List.map_append, hb']; rfl
        · rw [hss1, h2, ht, List.map_append, ha]; rfl
      · rename_i hge
        have : i.val = L.length := by
          have : ¬ i.val < P.val.length := by simpa using hge
          omega
        rw [this, List.take_length] at h1 h2
        exact (spec_ok _).mpr ⟨h1, h2⟩
    · exact ⟨by simp, by simp, by simp⟩
  rintro ⟨ps, ss⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold host_log.HostLog.msm_vec host_log.HostLog.next_point
  step with alloc.vec.Vec.push_spec log.calls (host_log.Call.G1Msm ps ss) hc as ⟨v, hv⟩
  step as ⟨u, hu'⟩
  split
  · rename_i hlt
    have hlt : log.points_used.val < log.answers.points.val.length := by simpa using hlt
    step as ⟨a, ha⟩
    exact ⟨ps, ss, v, u, h1, h2, hv, hu', by rw [ha, List.getD_eq_getElem _ _ hlt], rfl⟩
  · rename_i hge
    have hge : log.answers.points.val.length ≤ log.points_used.val := by simpa using hge
    simp only [bind_ok]
    apply (spec_ok _).mpr
    exact ⟨ps, ss, v, u, h1, h2, hv, hu', by rw [List.getD_eq_default _ _ hge]; rfl, rfl⟩

end Shplemini.Core
