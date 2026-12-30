import FieldProof.ShpleminiCoreFold
import FieldProof.ClaimsConsistency
/-! `ultrahonk_core::shplemini::batch_opening_claim` gives the model's `claim`, on a `HostLog`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- The core error of the same name; the stage gives only these four. -/
def coreErr : reference_error.VerifyError → ultrahonk_core.CheckError
  | .SumcheckFailed => .SumcheckFailed
  | .GeminiChallengeInSubgroup => .GeminiChallengeInSubgroup
  | .ConsistencyCheckFailed => .ConsistencyCheckFailed
  | _ => .ShpleminiFailed

theorem rounds_v (x : U64) :
    ultrahonk_core.shplemini.rounds x ⦃ r =>
      if x.val = 0 ∨ 25 < x.val then r = .Err .ShpleminiFailed
      else ∃ n : Usize, r = .Ok n ∧ n.val = x.val ⦄ := by
  unfold ultrahonk_core.shplemini.rounds
  simp only [ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N]
  split
  · rename_i h
    simp only [spec_ok]
    rw [ite_eq_left (Or.inl (by rw [h]; rfl))]; trivial
  · rename_i h
    have h0 : x.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have hcast : lift (UScalar.cast .U64 (25#usize)) ⦃ c => c.val = 25 ⦄ := by
      simp only [lift, spec_ok]; simp
    step with hcast as ⟨i, hi⟩
    split
    · rename_i h1
      have : 25 < x.val := by scalar_tac
      simp only [spec_ok]
      rw [ite_eq_left (Or.inr this)]; trivial
    · rename_i h1
      have hle : x.val ≤ 25 := by scalar_tac
      simp only [lift, bind_ok, spec_ok]
      rw [ite_eq_right (by omega)]
      refine ⟨_, rfl, ?_⟩
      rw [UScalar.cast_val_eq]
      apply Nat.mod_eq_of_lt
      have : 25 < 2 ^ UScalarTy.Usize.numBits := by
        have := System.Platform.numBits_eq
        simp only [UScalarTy.numBits]
        rcases this with h | h <;> rw [h] <;> norm_num
      omega

theorem msm_size_v (s : Scalars) (n : Usize) (hn : n.val ≤ 25) (hs : s.n = n.val) :
    ultrahonk_core.types.msm_size s.zk n ⦃ m => m.val = msmSize s ⦄ := by
  unfold ultrahonk_core.types.msm_size ultrahonk_core.types.NUMBER_UNSHIFTED_ZK
  simp only [ultrahonk_core.types.NUMBER_UNSHIFTED, ultrahonk_core.types.NUM_MASKING_POLYNOMIALS,
    ultrahonk_core.types.LIBRA_COMMITMENTS]
  unfold msmSize
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    omega
  · step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    omega

/-- The model's consistency outcome as a core result. -/
def outRes : Consistency.Outcome → core.result.Result Unit ultrahonk_core.CheckError
  | .Accept => .Ok ()
  | .GeminiChallengeInSubgroup => .Err .GeminiChallengeInSubgroup
  | .ConsistencyCheckFailed => .Err .ConsistencyCheckFailed

theorem consist_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (z) (hz : pf.zk = some z) (n : Usize) (hn : n.val ≤ 25) (hs : s.n = n.val) :
    ultrahonk_core.shplemini.check_consistency z tp n ⦃ r =>
      r = outRes (Consistency.refOutcome s.L s.R s.u s.le s.n) ⦄ := by
  unfold ultrahonk_core.shplemini.check_consistency
  obtain ⟨-, -, -, hle, hL⟩ := hr.zkp z hz
  apply spec_mono (Consistency.Core.core_check_spec z.libra_poly_evals tp.gemini_r
    tp.sumcheck_u_challenges z.libra_evaluation n hn (fun k hk => (hL k hk).1) hr.R.1
    (fun k hk => (hr.u k hk).1) hle.1)
  intro r hres
  rw [hres, hr.R.2, hle.2]
  unfold Consistency.Core.coreOutcome Consistency.refOutcome
  by_cases hx : s.R ^ 256 - 1 = 0
  · rw [ite_eq_left hx, ite_eq_left hx]; rfl
  · rw [ite_eq_right hx, ite_eq_right hx, hs]
    have e : Consistency.optDiff (Consistency.Core.fr z.libra_poly_evals) s.R
        (Consistency.Core.fr tp.sumcheck_u_challenges) s.le n.val = 0 ↔
        Consistency.naiveDiff s.L s.R s.u s.le n.val = 0 := by
      rw [Consistency.optDiff_eq_zero_iff _ _ _ _ _ hn hx,
        Consistency.naiveDiff_congr (Consistency.Core.fr z.libra_poly_evals) s.L
          (Consistency.Core.fr tp.sumcheck_u_challenges) s.u _ _ _ (fun k hk => (hL k hk).2)
          (fun k hk => (hr.u k (by omega)).2)]
    by_cases h : Consistency.naiveDiff s.L s.R s.u s.le n.val = 0
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (fun h' => h (e.mp h')), ite_eq_right h]; rfl

/-- The result of `batch_opening_claim` once the hint is right. -/
def ClaimRes (s : Scalars) (p : Points)
    (res : core.result.Result Claim ultrahonk_core.CheckError) : Prop :=
  match claim s p with
  | .error e => res = .Err (coreErr e)
  | .ok _ => ∃ c, res = .Ok c ∧ Filled s p c (msmSize s) ∧ c.len.val = msmSize s

/-- The three ways `batch_opening_claim` ends. -/
def ClaimPost (s : Scalars) (p : Points) (log : host_log.HostLog)
    (res : core.result.Result Claim ultrahonk_core.CheckError) (log' : host_log.HostLog) : Prop :=
  if s.n = 0 ∨ 25 < s.n ∨ ∃ i < batchSize s, den s i = 0 then
    res = .Err .ShpleminiFailed ∧ log' = log
  else Hinted log (Pd (den s) (batchSize s)) log' ∧
    if Pd (den s) (batchSize s) * hint log = 1 then ClaimRes s p res
    else res = .Err .ShpleminiFailed

/-- The two last slots, as the core writes them. -/
theorem last_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp) (c : Claim)
    (x zz : A9) (b b1 : Usize) (h1 : 1 ≤ s.n) (hn : s.n ≤ 25) (hc : Filled s p c (B s))
    (hx : PV x (ct s)) (hzz : PV zz s.z) (hb : b.val = B s) (hb1 : b1.val = B s + 1) (l : Usize) :
    Filled s p { commitments := (c.commitments.set b genPoint).set b1 pf.kzg_quotient,
                 scalars := (c.scalars.set b x).set b1 zz, len := l } (msmSize s) := by
  have hB : B s ≤ 65 := by
    have := mask_le s
    unfold B U; split <;> omega
  rw [msmSize_eq]
  have f0 := hc.set b b x genPoint hb hb (by omega) (by rw [scalar_B s h1]; exact hx)
    (point_B s p h1).symm l
  exact f0.set b1 b1 zz _ hb1 hb1 (by omega) (by rw [scalar_B1 s h1]; exact hzz)
    (by rw [point_B1 s p h1]; exact hr.kzg) l

theorem claim_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp) (lcs : U64)
    (hs : s.n = lcs.val) (log : host_log.HostLog) (hh : log.hints.val.length < Usize.max) :
    ultrahonk_core.shplemini.batch_opening_claim HI log pf lcs vk tp genPoint ⦃ r log' =>
      ClaimPost s p log r log' ⦄ := by
  unfold ultrahonk_core.shplemini.batch_opening_claim
  step with rounds_v lcs as ⟨r, hrn⟩
  rw [← hs] at hrn
  by_cases hbad : s.n = 0 ∨ 25 < s.n
  · rw [ite_eq_left hbad] at hrn
    subst hrn
    apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) _)
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    apply spec_bind (Pₘ := fun x => x = core.result.Result.Err
      ultrahonk_core.CheckError.ShpleminiFailed) ((spec_ok _).mpr rfl)
    rintro _ rfl
    apply (spec_ok _).mpr
    show ClaimPost s p log (.Err .ShpleminiFailed) log
    unfold ClaimPost
    rw [ite_eq_left (by tauto)]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right hbad] at hrn
  obtain ⟨n, rfl, hn⟩ := hrn
  push Not at hbad
  obtain ⟨hn0, hn25⟩ := hbad
  have h1 : 1 ≤ n.val := by omega
  have hn25' : n.val ≤ 25 := by omega
  have hsn : s.n = n.val := hn.symm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [← hr.zk]
  step with number_unshifted_v s as ⟨un, hun⟩
  step with squares_v s _ hr.R n hn25' h1 as ⟨q, hq⟩
  unfold ultrahonk_core.field.Fr.zero_array
  simp only [bind_ok]
  apply spec_bind (inverted_v s p pf vk tp hr log hh q _ n hn25' h1 hsn hq)
  rintro ⟨r1, log1, w⟩ ⟨hinv, hw⟩
  have hinv : InvPost (den s) (batchSize s) log r1 log1 := hinv
  rcases r1 with v | e
  swap
  · apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) e)
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    apply spec_bind (Pₘ := fun x => x = core.result.Result.Err e) ((spec_ok _).mpr rfl)
    rintro _ rfl
    apply (spec_ok _).mpr
    show ClaimPost s p log (.Err e) log1
    unfold InvPost at hinv
    unfold ClaimPost
    split at hinv
    · rename_i h
      rw [ite_eq_left (Or.inr (Or.inr h))]
      exact ⟨by cases hinv.1; rfl, hinv.2⟩
    · rename_i h
      rw [ite_eq_right (by push Not at h ⊢; exact ⟨hn0, hn25, h⟩)]
      refine ⟨hinv.1, ?_⟩
      have := hinv.2
      split at this
      · obtain ⟨_, h', -⟩ := this; cases h'
      · rename_i hne
        rw [ite_eq_right hne]; cases this; rfl
  unfold InvPost at hinv
  split at hinv
  · exact absurd hinv.1 (by simp)
  rename_i hden
  obtain ⟨hl, hinv⟩ := hinv
  split at hinv
  swap
  · exact absurd hinv (by simp)
  rename_i hone
  obtain ⟨v', e, hv⟩ := hinv
  cases e
  have hv : Pre v (di s) (batchSize s) := hv
  have hpost : ∀ res, ClaimRes s p res → ClaimPost s p log res log1 := by
    intro res h
    unfold ClaimPost
    rw [ite_eq_right (by push Not at hden ⊢; exact ⟨hn0, hn25, hden⟩), ite_eq_left hone]
    exact ⟨hl, h⟩
  have hclaim : claim s p = if s.zk then
      match Consistency.refOutcome s.L s.R s.u s.le s.n with
      | .Accept => .ok (terms s p)
      | .GeminiChallengeInSubgroup => .error .GeminiChallengeInSubgroup
      | .ConsistencyCheckFailed => .error .ConsistencyCheckFailed
    else .ok (terms s p) := by
    unfold claim
    rw [ite_eq_right (by push Not; exact ⟨hn0, hn25⟩), ite_eq_right hden]
    by_cases hz : s.zk = true
    · rw [ite_eq_left hz, ite_eq_left hz]
      cases Consistency.refOutcome s.L s.R s.u s.le s.n <;> rfl
    · rw [ite_eq_right hz, ite_eq_right hz]
  have hfe : foldEnd s ≤ batchSize s := by unfold batchSize; omega
  have hfe' : foldEnd s = 3 * n.val + 1 := by unfold foldEnd; omega
  have hUle : U s ≤ 37 := by have := mask_le s; unfold U; omega
  simp only [host_log.Bytes64.Insts.CoreCloneClone.clone, bind_ok]
  step with msm_size_v s n hn25' hsn as ⟨m, hm⟩
  apply spec_bind (entity_v s p pf vk tp hr _ v (hv.mono (by omega)))
  rintro ⟨be, c⟩ ⟨hbe, hc, hcl⟩
  dsimp only at hbe hc hcl ⊢
  step with fold_pos_v s p pf vk tp hr be hbe q w v n hn25' hsn hq hw (hv.mono (by omega))
    as ⟨fp, hfp⟩
  step with rd_v fp 0#usize _ (by simp) (hfp 0 (by omega)) as ⟨f, hf⟩
  step with rd_v v 0#usize _ (by simp) (hv 0 (by omega)) as ⟨f1, hf1⟩
  step with mul_ff_ss f f1 _ _ hf hf1 as ⟨f2, hf2⟩
  step with rd_v _ 0#usize _ (by simp) (hr.a 0 (by omega)) as ⟨f3, hf3⟩
  step with mul_ff_ss f3 _ _ _ hf3 hr.nu as ⟨f4, hf4⟩
  step with rd_v v 1#usize _ (by simp) (hv 1 (by omega)) as ⟨f5, hf5⟩
  step with mul_ff_os f4 f5 _ _ hf4 hf5 as ⟨f6, hf6⟩
  step with add_os f2 f6 _ _ hf2 hf6 as ⟨f7, hf7⟩
  step with to_plain_v f7 _ hf7 as ⟨k0, hk0⟩
  have hk0 : PV k0 (ct0 s) := PV.of_eq hk0 (by unfold ct0; simp)
  apply spec_bind (fold_terms_v s p pf vk tp hr c v fp k0 n un hn25' h1 hsn hun hc
    (hv.mono hfe) hfp hk0)
  rintro ⟨⟨k1, bc⟩, c1⟩ ⟨hk1, hbc, hc1, hcl1⟩
  dsimp only at hk1 hbc hc1 hcl1 ⊢
  step as ⟨bd, hbd⟩
  have hbd : bd.val = U s + s.n := by omega
  apply spec_bind (Pₘ := fun (x : Option (ultrahonk_core.proof.ZkProof host_log.Bytes64) ×
      Claim × A9 × Usize) => x.1 = pf.zk ∧ Filled s p x.2.1 (B s) ∧ PV x.2.2.1 (ct s) ∧
        x.2.2.2.val = B s ∧ x.2.1.len.val = msmSize s)
  · rcases hpz : pf.zk with _ | z
    · have hz : s.zk = false := by rw [hr.zk, hpz]; rfl
      apply (spec_ok _).mpr
      refine ⟨rfl, by rw [B_false s hz]; exact hc1, ?_, by rw [B_false s hz]; exact hbd,
        by rw [hcl1, hcl]; exact hm⟩
      unfold ct; rw [ite_eq_right (by rw [hz]; decide)]; exact hk1
    · have hz : s.zk = true := by rw [hr.zk, hpz]; rfl
      dsimp only
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      apply spec_bind (libra_v s p pf vk tp hr z hpz c1 v k1 bc bd i2 hn25 (by omega) hbd
        (by omega) hc1 hv hk1 hbc)
      rintro ⟨k2, c2⟩ ⟨hk2, hc2, hcl2⟩
      simp only [ultrahonk_core.types.LIBRA_COMMITMENTS]
      step as ⟨b2, hb2⟩
      refine ⟨hc2, ?_, by rw [B_true s hz]; omega, by rw [hcl2, hcl1, hcl]; exact hm⟩
      unfold ct; rw [ite_eq_left hz]; exact hk2
  rintro ⟨o, c2, k2, b⟩ ⟨ho, hc2, hk2, hb, hcl2⟩
  dsimp only at ho hc2 hk2 hb hcl2 ⊢
  have hB : B s ≤ 65 := by
    have := mask_le s
    unfold B U; split <;> omega
  have hb67 : b.val < (67#usize).val := by simp; omega
  have hidx : Array.index_mut_usize c2.scalars b =
      ok (c2.scalars.val[b.val]!, c2.scalars.set b) := by
    unfold Array.index_mut_usize
    rw [index_ok' c2.scalars b hb67]; exact bind_tc_ok _ _
  subst ho
  rcases hpz : pf.zk with _ | z
  · have hz : s.zk = false := by rw [hr.zk, hpz]; rfl
    change (Std.bind (ultrahonk_core.shplemini.put CI c2.commitments b genPoint) _) ⦃ _ ⦄
    rw [put_ok _ _ _ (by omega), hidx]; simp only [bind_ok]
    step as ⟨b1, hb1⟩
    rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
    step with to_plain_v _ _ hr.z as ⟨zz, hzz⟩
    rw [update_ok _ b1 _ (show b1.val < (67#usize).val by simp; omega)]; simp only [bind_ok]
    apply (spec_ok _).mpr
    refine hpost _ ?_
    unfold ClaimRes
    rw [hclaim, ite_eq_right (by rw [hz]; decide)]
    exact ⟨_, rfl, last_v s p pf vk tp hr c2 k2 zz b b1 (by omega) hn25 hc2 hk2 hzz hb
      (by omega) _, hcl2⟩
  · have hz : s.zk = true := by rw [hr.zk, hpz]; rfl
    rw [ite_eq_left hz] at hclaim
    change (Std.bind (ultrahonk_core.shplemini.put CI c2.commitments b genPoint) _) ⦃ _ ⦄
    rw [put_ok _ _ _ (by omega), hidx]; simp only [bind_ok]
    step with consist_v s p pf vk tp hr z hpz n hn25' hsn as ⟨r2, hr2⟩
    subst hr2
    have herr : ∀ e e', claim s p = .error e → coreErr e = e' →
        ∀ r3, r3 = core.result.Result.Err e' → ClaimPost s p log r3 log1 := by
      intro e e' h1 h2 r3 h3
      refine hpost _ ?_
      unfold ClaimRes; rw [h1, h3, ← h2]
    cases hout : Consistency.refOutcome s.L s.R s.u s.le s.n
    · have h1 := hclaim
      rw [hout] at h1
      simp only [outRes, bind_ok]
      step as ⟨b1, hb1⟩
      rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
      step with to_plain_v _ _ hr.z as ⟨zz, hzz⟩
      rw [update_ok _ b1 _ (show b1.val < (67#usize).val by simp; omega)]; simp only [bind_ok]
      apply (spec_ok _).mpr
      refine hpost _ ?_
      unfold ClaimRes
      rw [h1]
      exact ⟨_, rfl, last_v s p pf vk tp hr c2 k2 zz b b1 (by omega) hn25 hc2 hk2 hzz hb
        (by omega) _, hcl2⟩
    · have h1 := hclaim
      rw [hout] at h1
      simp only [outRes, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      apply (spec_ok _).mpr
      exact herr _ _ h1 rfl _ rfl
    · have h1 := hclaim
      rw [hout] at h1
      simp only [outRes, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      apply (spec_ok _).mpr
      exact herr _ _ h1 rfl _ rfl

end Shplemini.Core
