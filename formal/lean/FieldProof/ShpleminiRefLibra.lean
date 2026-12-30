import FieldProof.ShpleminiRef
/-! The spec of the reference `libra_terms` in `src/reference_shplemini.rs`: the five Libra opening
claims fill three slots of the MSM and give the model's constant term. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Claims (U4)
open Sumcheck (F)
open Consistency (fa Red)

theorem libra_claim_some (d e nu : U4) (st : U4 × U4) (dv ev nv bv cv : F)
    (hd : RV d dv) (he : RV e ev) (hnu : RV nu nv) (hb : RV st.1 bv) (hc : RV st.2 cv) :
    reference_shplemini.libra_claim d (some e) nu st ⦃ b st' =>
      RV b (-(dv * bv)) ∧ RV st'.1 (bv * nv) ∧ RV st'.2 (cv + dv * bv * ev) ⦄ := by
  obtain ⟨b, c⟩ := st
  unfold reference_shplemini.libra_claim
  show (do
    let sf ← reference.mul_mod d b
    let b1 ← reference.mul_mod b nu
    let c1 ← (do
      let u ← reference.mul_mod sf e
      reference.add_mod c u)
    let u ← reference_shplemini.neg sf
    ok (u, b1, c1)) ⦃ _ ⦄
  step with mul_RV d b _ _ hd.2 hb.2 as ⟨sf, hsf⟩
  step with mul_RV b nu _ _ hb.2 hnu.2 as ⟨b1, hb1⟩
  step with mul_RV sf e _ _ hsf.2 he.2 as ⟨u, hu⟩
  step with add_RV c u _ _ hc hu as ⟨c1, hc1⟩
  step with neg_RV sf _ hsf as ⟨u2, hu2⟩
  exact ⟨hu2, hb1, hc1⟩

theorem libra_claim_none (d nu : U4) (st : U4 × U4) (dv nv bv cv : F)
    (hd : RV d dv) (hnu : RV nu nv) (hb : RV st.1 bv) (hc : RV st.2 cv) :
    reference_shplemini.libra_claim d none nu st ⦃ b st' =>
      RV b (-(dv * bv)) ∧ RV st'.1 (bv * nv) ∧ RV st'.2 cv ⦄ := by
  obtain ⟨b, c⟩ := st
  unfold reference_shplemini.libra_claim
  show (do
    let sf ← reference.mul_mod d b
    let b1 ← reference.mul_mod b nu
    let c1 ← ok c
    let u ← reference_shplemini.neg sf
    ok (u, b1, c1)) ⦃ _ ⦄
  step with mul_RV d b _ _ hd.2 hb.2 as ⟨sf, hsf⟩
  step with mul_RV b nu _ _ hb.2 hnu.2 as ⟨b1, hb1⟩
  step with neg_RV sf _ hsf as ⟨u2, hu2⟩
  exact ⟨hu2, hb1, hc⟩

theorem libra_terms_spec (s : Scalars) (p : Points)
    (claim : reference_shplemini.BatchOpeningClaim) (zk : reference_transcript.ZkProof)
    (tp : reference_transcript.Transcript) (inv : Array U4 78#usize) (st : U4 × U4)
    (boundary fe : Usize) (hzk : s.zk = true) (h1 : 1 ≤ s.n) (h25 : s.n ≤ 25)
    (hb : boundary.val = U s + s.n) (hfe : fe.val = foldEnd s)
    (hnu : RV tp.shplonk_nu s.nu) (hinv : ∀ i < foldEnd s + 2, RV (inv.val[i]!) (di s i))
    (hL : ∀ j < 4, RV (zk.libra_poly_evals.val[j]!) (s.L j))
    (hlib : ∀ j < 3, zk.libra_commitments.val[j]! = p.libra j)
    (hst1 : RV st.1 (s.nu ^ (2 * s.n))) (hst2 : RV st.2 (ctFold s))
    (hS : SDone s claim.scalars (U s + s.n)) (hC : CDone s p claim.commitments (U s + s.n)) :
    reference_shplemini.libra_terms claim zk tp inv st boundary fe ⦃ res =>
      RV res.1 (ctZk s) ∧ SDone s res.2.scalars (U s + s.n + 3) ∧
      CDone s p res.2.commitments (U s + s.n + 3) ⦄ := by
  unfold reference_shplemini.libra_terms
  have hU37 := U_le s
  have hfe' : fe.val ≤ 76 := by unfold foldEnd at hfe; omega
  have hb' : boundary.val ≤ 62 := by omega
  have hL0 : libraDen s 0 = di s 0 := by simp [libraDen]
  have hL1 : libraDen s 1 = di s (foldEnd s) := by simp [libraDen]
  have hL2 : libraDen s 2 = di s 0 := by simp [libraDen]
  have hL3 : libraDen s 3 = di s (foldEnd s + 1) := by simp [libraDen]
  have hL4 : libraDen s 4 = di s 0 := by simp [libraDen]
  have P0 : point s p (U s + s.n) = p.libra 0 := by
    simpa using point_libra s p hzk h1 0 (by omega)
  have P1 := point_libra s p hzk h1 1 (by omega)
  have P2 := point_libra s p hzk h1 2 (by omega)
  step as ⟨d0, hd0e⟩
  have hd0 := hinv 0 (by omega)
  rw [← idx' _ 0 d0 (by scalar_tac) hd0e] at hd0
  step as ⟨l0, hl0e⟩
  have hl0 := hL 0 (by omega)
  rw [← idx' _ 0 l0 (by scalar_tac) hl0e] at hl0
  step with libra_claim_some d0 l0 tp.shplonk_nu st _ _ _ _ _ hd0 hl0 hnu hst1 hst2
    as ⟨b0, st1, hb0, hs1, hc1⟩
  step as ⟨d1, hd1e⟩
  have hd1 := hinv fe.val (by omega)
  rw [← idx' _ fe.val d1 (by scalar_tac) hd1e, hfe] at hd1
  step as ⟨l1, hl1e⟩
  have hl1 := hL 1 (by omega)
  rw [← idx' _ 1 l1 (by scalar_tac) hl1e] at hl1
  step with libra_claim_some d1 l1 tp.shplonk_nu st1 _ _ _ _ _ hd1 hl1 hnu hs1 hc1
    as ⟨b1, st2, hb1, hs2, hc2⟩
  step as ⟨l2, hl2e⟩
  have hl2 := hL 2 (by omega)
  rw [← idx' _ 2 l2 (by scalar_tac) hl2e] at hl2
  step with libra_claim_some d0 l2 tp.shplonk_nu st2 _ _ _ _ _ hd0 hl2 hnu hs2 hc2
    as ⟨b2, st3, hb2, hs3, hc3⟩
  step as ⟨i, hi⟩
  step as ⟨d3, hd3e⟩
  have hd3 := hinv i.val (by omega)
  rw [← idx' _ i.val d3 (by scalar_tac) hd3e, hi, hfe] at hd3
  step with libra_claim_none d3 tp.shplonk_nu st3 _ _ _ _ hd3 hnu hs3 hc3
    as ⟨b3, st4, hb3, hs4, hc4⟩
  step as ⟨l3, hl3e⟩
  have hl3 := hL 3 (by omega)
  rw [← idx' _ 3 l3 (by scalar_tac) hl3e] at hl3
  step with libra_claim_some d0 l3 tp.shplonk_nu st4 _ _ _ _ _ hd0 hl3 hnu hs4 hc4
    as ⟨b4, st5, hb4, hs5, hc5⟩
  step as ⟨u7, hu7⟩
  simp [Array.make] at hu7
  rw [← hu7] at hb0
  step as ⟨a, hae⟩
  step as ⟨u8, hu8⟩
  simp [Array.make] at hu8
  rw [← hu8] at hb1
  step as ⟨u9, hu9⟩
  simp [Array.make] at hu9
  rw [← hu9] at hb2
  step with add_RV u8 u9 _ _ hb1 hb2 as ⟨u10, hu10⟩
  simp only [reference_shplemini.SMALL_IPA_BOUNDARY_OPENING_IDX]
  step as ⟨u11, hu11⟩
  simp [Array.make] at hu11
  rw [← hu11] at hb3
  step with add_RV u10 u11 _ _ hu10 hb3 as ⟨u12, hu12⟩
  step as ⟨i1, hi1⟩
  step as ⟨a1, ha1⟩
  simp only [reference_shplemini.NUM_SMALL_IPA_OPENING_CLAIMS]
  step as ⟨i2, hi2⟩
  step as ⟨u13, hu13⟩
  simp [Array.make, hi2] at hu13
  rw [← hu13] at hb4
  step as ⟨i3, hi3⟩
  step as ⟨a2, ha2⟩
  step as ⟨c0, hc0e⟩
  step as ⟨a4, ha4⟩
  step as ⟨c1, hc1e⟩
  step as ⟨a6, ha6⟩
  step as ⟨c2, hc2e⟩
  step as ⟨a8, ha8⟩
  have HS1 : SDone s a (U s + s.n + 1) := by
    rw [hae]
    refine sdone_set s _ _ boundary u7 hb (by omega) hS ⟨hb0.1, ?_⟩
    rw [hb0.2, scalar_lib0 s hzk h1, sfLibra, hL0, add_zero]
  have HS2 : SDone s a1 (U s + s.n + 2) := by
    rw [ha1]
    refine sdone_set s _ _ i1 u12 (by omega) (by omega) HS1 ⟨hu12.1, ?_⟩
    rw [hu12.2, scalar_lib1 s hzk h1, sfLibra, sfLibra, sfLibra, hL1, hL2, hL3]
    ring
  have HS3 : SDone s a2 (U s + s.n + 3) := by
    rw [ha2]
    refine sdone_set s _ _ i3 u13 (by omega) (by omega) HS2 ⟨hb4.1, ?_⟩
    rw [hb4.2, scalar_lib2 s hzk h1, sfLibra, hL4]
    ring
  have HC1 : CDone s p a4 (U s + s.n + 1) := by
    rw [ha4]
    refine cdone_set s p _ _ boundary c0 hb (by omega) hC ?_
    rw [P0, idx' _ 0 c0 (by scalar_tac) hc0e, hlib 0 (by omega)]
  have HC2 : CDone s p a6 (U s + s.n + 2) := by
    rw [ha6]
    refine cdone_set s p _ _ i1 c1 (by omega) (by omega) HC1 ?_
    rw [P1, idx' _ 1 c1 (by scalar_tac) hc1e, hlib 1 (by omega)]
  have HC3 : CDone s p a8 (U s + s.n + 3) := by
    rw [ha8]
    refine cdone_set s p _ _ i3 c2 (by omega) (by omega) HC2 ?_
    rw [P2, idx' _ 2 c2 (by scalar_tac) hc2e, hlib 2 (by omega)]
  have HCT : RV st5.2 (ctZk s) := by
    refine ⟨hc5.1, ?_⟩
    rw [hc5.2, ctZk, sfLibra, sfLibra, sfLibra, sfLibra, hL0, hL1, hL2, hL4]
    ring
  exact (spec_ok _).2 ⟨HCT, HS3, HC3⟩

end Shplemini
