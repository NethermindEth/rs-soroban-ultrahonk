import FieldProof.ShpleminiRefLibra
import FieldProof.ShpleminiRefConsistency
import FieldProof.ShpleminiCoreOps
import FieldProof.ClaimsConsistency
/-! The spec of the reference `batch_opening_claim` in `src/reference_shplemini.rs`: it returns
the model's error, or fills the MSM slots with the model's points and scalars. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Claims (U4)
open Sumcheck (F)
open Consistency (fa Red)
open Core (update_ok)
open Rel.Core (index_ok')

/-- The reference inputs hold the model's values, below `r`. -/
structure RepRef (s : Scalars) (p : Points) (pf : reference_transcript.Proof)
    (vk : reference_shplemini.VerificationKey) (tp : reference_transcript.Transcript) :
    Prop where
  zk : s.zk = pf.zk.isSome
  n : s.n = vk.log_circuit_size.val
  e : ∀ k < 41, RV (pf.sumcheck_evaluations.val[k]!) (s.e k)
  a : ∀ k < 25, RV (pf.gemini_a_evaluations.val[k]!) (s.a k)
  u : ∀ k < 25, RV (tp.sumcheck_u_challenges.val[k]!) (s.u k)
  rho : RV tp.rho s.rho
  R : RV tp.gemini_r s.R
  nu : RV tp.shplonk_nu s.nu
  z : RV tp.shplonk_z s.z
  q : pf.shplonk_q = p.q
  kzg : pf.kzg_quotient = p.kzg
  vk : ∀ k < 28, vk.commitments.val[k]! = p.vk k
  wit : ∀ k < 8, p.wit k = witPoint pf k
  fold : ∀ k < 24, pf.gemini_fold_comms.val[k]! = p.fold k
  zkp : ∀ x, pf.zk = some x → x.gemini_masking_poly = p.mask ∧ RV x.gemini_masking_eval s.me ∧
    (∀ k < 3, x.libra_commitments.val[k]! = p.libra k) ∧ RV x.libra_evaluation s.le ∧
    ∀ k < 4, RV (x.libra_poly_evals.val[k]!) (s.L k)

/-- The outcome depends only on the entries that the check reads. -/
theorem outcome_congr (e e' : ℕ → F) (x : F) (u u' : ℕ → F) (le : F) (n : ℕ) (hn : n ≤ 25)
    (he : ∀ k < 4, e k = e' k) (hu : ∀ k < 25, u k = u' k) :
    Consistency.refOutcome e x u le n = Consistency.refOutcome e' x u' le n := by
  unfold Consistency.refOutcome
  rw [Consistency.naiveDiff_congr e e' u u' _ _ _ he fun k hk => hu k (by omega)]

theorem consistency_ref (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : RepRef s p pf vk tp)
    (x : reference_transcript.ZkProof) (hx : pf.zk = some x) (n : Usize) (hn : n.val ≤ 25)
    (hs : s.n = n.val) :
    reference_consistency.evals_consistency x.libra_poly_evals tp.gemini_r
      tp.sumcheck_u_challenges x.libra_evaluation n ⦃ res =>
        res = consRes (Consistency.refOutcome s.L s.R s.u s.le s.n) ⦄ := by
  obtain ⟨-, -, -, hle, hL⟩ := hr.zkp x hx
  apply spec_mono (evals_consistency_spec x.libra_poly_evals tp.gemini_r
    tp.sumcheck_u_challenges x.libra_evaluation n hn (fun k hk => (hL k hk).1) hr.R.1 hle.1)
  intro res h
  rw [h, hr.R.2, hle.2, hs, outcome_congr (fa x.libra_poly_evals) s.L _
    (fa tp.sumcheck_u_challenges) s.u _ _ hn (fun k hk => (hL k hk).2)
    (fun k hk => (hr.u k hk).2)]

theorem masking_spec (s : Scalars) (b : Bool) (hb : s.zk = b) :
    (if b then ok reference_shplemini.NUM_MASKING_POLYNOMIALS else ok 0#usize) ⦃ m =>
      m.val = mask s ⦄ := by
  unfold mask
  cases b <;> simp [hb, reference_shplemini.NUM_MASKING_POLYNOMIALS]

theorem unshifted_spec (s : Scalars) (b : Bool) (hb : s.zk = b) :
    reference_shplemini.number_unshifted b ⦃ m => m.val = U s ⦄ := by
  unfold reference_shplemini.number_unshifted U mask
  cases b
  · simp [hb, reference_shplemini.NUMBER_UNSHIFTED]
  · simp only [↓reduceIte, hb]
    unfold reference_shplemini.NUMBER_UNSHIFTED_ZK
    simp only [reference_shplemini.NUMBER_UNSHIFTED, reference_shplemini.NUM_MASKING_POLYNOMIALS]
    step as ⟨i, hi⟩
    exact hi

theorem ref_msm_size_spec (s : Scalars) (b : Bool) (hb : s.zk = b) (n : Usize) (hn : n.val ≤ 25)
    (hs : s.n = n.val) :
    reference_shplemini.msm_size b n ⦃ m => m.val = msmSize s ⦄ := by
  unfold reference_shplemini.msm_size msmSize reference_shplemini.NUMBER_UNSHIFTED_ZK
  simp only [reference_shplemini.NUMBER_UNSHIFTED, reference_shplemini.NUM_MASKING_POLYNOMIALS,
    reference_shplemini.LIBRA_COMMITMENTS]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, hb]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    omega
  · simp only [↓reduceIte, hb]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    omega

/-- develop's `generator` is `genPoint`. -/
theorem generator_eq : reference_shplemini.generator = ok genPoint := by
  unfold reference_shplemini.generator
  dsimp only
  rw [update_ok _ _ _ (by simp)]
  simp only [bind_ok]
  rw [update_ok _ _ _ (by simp)]
  rfl

theorem index_mut_ok {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_mut_usize a i = ok (a.val[i.val]!, a.set i) := by
  unfold Array.index_mut_usize
  rw [index_ok' a i h]; exact bind_tc_ok _ _

theorem B_le (s : Scalars) (h : s.n ≤ 25) : B s ≤ 65 := by
  have := mask_le s
  unfold B U; split <;> omega

/-- Slots `B` and `B + 1` complete the arrays. -/
theorem done_last (s : Scalars) (p : Points) (sc : Array U4 67#usize) (c : Array Point 67#usize)
    (h1 : 1 ≤ s.n) (h25 : s.n ≤ 25) (b b1 : Usize) (hb : b.val = B s) (hb1 : b1.val = B s + 1)
    (hS : SDone s sc (B s)) (hC : CDone s p c (B s)) (x z : U4) (hx : RV x (ct s))
    (hz : RV z s.z) : SDone s ((sc.set b x).set b1 z) (msmSize s) ∧
      CDone s p ((c.set b genPoint).set b1 p.kzg) (msmSize s) := by
  have := B_le s h25
  rw [msmSize_eq]
  exact ⟨sdone_set s _ _ b1 z hb1 (by omega)
      (sdone_set s sc _ b x hb (by omega) hS (by rw [scalar_B s h1]; exact hx))
      (by rw [scalar_B1 s h1]; exact hz),
    cdone_set s p _ _ b1 _ hb1 (by omega)
      (cdone_set s p c _ b _ hb (by omega) hC (point_B s p h1).symm) (point_B1 s p h1).symm⟩

/-- The model's error, or the filled slots. -/
def RefClaim (s : Scalars) (p : Points)
    (res : core.result.Result reference_shplemini.BatchOpeningClaim
      reference_error.VerifyError) : Prop :=
  match claim s p with
  | .error e => res = .Err e
  | .ok _ => ∃ c, res = .Ok c ∧ c.len.val = msmSize s ∧ SDone s c.scalars (msmSize s) ∧
      CDone s p c.commitments (msmSize s)

theorem batch_opening_claim_spec (s : Scalars) (p : Points) (pf) (vk) (tp)
    (hr : RepRef s p pf vk tp) :
    reference_shplemini.batch_opening_claim pf vk tp ⦃ res => RefClaim s p res ⦄ := by
  unfold reference_shplemini.batch_opening_claim
  split
  · rename_i h0
    have : s.n = 0 := by rw [hr.n, h0]; rfl
    apply (spec_ok _).mpr
    unfold RefClaim claim
    rw [ite_eq_left (Or.inl this)]
  rename_i h0
  have h1 : 1 ≤ s.n := by
    have := hr.n
    rcases Nat.eq_zero_or_pos vk.log_circuit_size.val with h | h
    · exact absurd (UScalar.eq_of_val_eq h) h0
    · omega
  simp only [reference_shplemini.CONST_PROOF_SIZE_LOG_N]
  have hc25 : lift (UScalar.cast .U64 (25#usize)) ⦃ c => c.val = 25 ⦄ := by
    simp only [lift, spec_ok]; simp
  step with hc25 as ⟨i, hi⟩
  split
  · rename_i h
    have : 25 < s.n := by rw [hr.n]; scalar_tac
    apply (spec_ok _).mpr
    unfold RefClaim claim
    rw [ite_eq_left (Or.inr this)]
  rename_i h
  have h25 : s.n ≤ 25 := by rw [hr.n]; scalar_tac
  have hcn : lift (UScalar.cast .Usize vk.log_circuit_size) ⦃ n => n.val = s.n ⦄ := by
    simp only [lift, spec_ok]
    rw [hr.n]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
      have := hr.n
      have h2 : 25 < 2 ^ UScalarTy.Usize.numBits := by
        have := System.Platform.numBits_eq
        simp only [UScalarTy.numBits]
        rcases this with h | h <;> rw [h] <;> norm_num
      omega)
  step with hcn as ⟨n, hn⟩
  have hsn : s.n = n.val := hn.symm
  have hn1 : 1 ≤ n.val := by omega
  have hn25 : n.val ≤ 25 := by omega
  have hU37 := U_le s
  have hm1 := mask_le s
  have hSU := S_eq s
  apply spec_bind (masking_spec s _ hr.zk)
  intro masking hmask
  step with unshifted_spec s _ hr.zk as ⟨un, hun⟩
  step with compute_squares_spec tp.gemini_r n hr.R.1 hn1 hn25 as ⟨q, hq⟩
  rw [hr.R.2] at hq
  step with zero_RV as ⟨z0, hz0⟩
  step as ⟨i1, hi1⟩
  step as ⟨fe, hfe⟩
  have hfe : fe.val = foldEnd s := by unfold foldEnd; omega
  step with inverted_denominators_spec s _ tp q n hr.zk hsn hn1 hn25 hr.z hr.R hr.u hq
    as ⟨o, ho1, ho2⟩
  cases o with
  | none =>
    apply (spec_ok _).mpr
    unfold RefClaim claim
    rw [ite_eq_right (by push Not; omega), ite_eq_left (ho1.mp rfl)]
  | some inv =>
  have hden : ¬ ∃ i < batchSize s, den s i = 0 := fun h => by cases ho1.mpr h
  have hinv := ho2 inv rfl
  have hbs : foldEnd s ≤ batchSize s := by unfold batchSize; omega
  have hf4 : foldEnd s = 3 * n.val + 1 := by unfold foldEnd; omega
  dsimp only
  step as ⟨d0, hd0e⟩
  have hd0 := hinv 0 (by omega)
  rw [← idx' _ 0 d0 (by scalar_tac) hd0e] at hd0
  step as ⟨d1, hd1e⟩
  have hd1 := hinv 1 (by omega)
  rw [← idx' _ 1 d1 (by scalar_tac) hd1e] at hd1
  step with mul_RV _ d1 _ _ hr.nu.2 hd1.2 as ⟨u1, hu1⟩
  step with add_RV d0 u1 _ _ hd0 hu1 as ⟨us', hus⟩
  step as ⟨d2, hd2e⟩
  have hd2 := hinv 2 (by omega)
  rw [← idx' _ 2 d2 (by scalar_tac) hd2e] at hd2
  step with sub_RV d0 u1 _ _ hd0 hu1 as ⟨u3, hu3⟩
  step with mul_RV d2 u3 _ _ hd2.2 hu3.2 as ⟨ss', hss⟩
  step with one_RV as ⟨o1, ho1'⟩
  step as ⟨sc0, hsc0⟩
  step as ⟨c0, hc0⟩
  step with neg_RV us' _ hus as ⟨usn, husn⟩
  step with neg_RV ss' _ hss as ⟨ssn, hssn⟩
  have hsc00 : RV (sc0.val[0]!) 1 := by
    rw [hsc0, aset_eq' _ _ _ 0 (by simp) (by simp)]; exact ho1'
  have hc00 : CDone s p c0 1 := by
    intro k hk
    have : k = 0 := by omega
    subst this
    rw [hc0, aset_eq' _ _ _ 0 (by simp) (by simp), point_zero]; exact hr.q
  apply spec_bind (unshifted_terms_spec s sc0 pf tp.rho usn un hun hr.rho husn hr.zk hr.e
    (fun x hx => (hr.zkp x hx).2.1) hsc00)
  rintro ⟨bat, sc1⟩ ⟨hb1, hb2, hsc1⟩
  dsimp only at hb1 hb2 hsc1
  simp only [uncurry_apply_pair, reference_shplemini.WL]
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  apply spec_bind (shifted_terms_spec s sc1 pf tp.rho ssn i3 bat (by unfold S; omega) hr.rho hssn
    hr.e hb1 hb2 hsc1)
  rintro ⟨be, sc2⟩ ⟨hbe, hS2⟩
  dsimp only at hbe hS2
  simp only [uncurry_apply_pair]
  step with entity_commitments_spec s p c0 pf vk masking hmask hr.zk
    (fun x hx => (hr.zkp x hx).1) hr.vk hr.wit hc00 as ⟨c1, hC1⟩
  step with compute_fold_pos_spec s tp.sumcheck_u_challenges pf.gemini_a_evaluations q inv be n
    hsn hn25 hr.u hr.a hq (fun i hi => hinv _ (by omega)) hbe as ⟨fp, hfp⟩
  step as ⟨f0, hf0e⟩
  have hf0 := hfp 0 (by omega)
  rw [← idx' _ 0 f0 (by scalar_tac) hf0e] at hf0
  step with mul_RV f0 d0 _ _ hf0.2 hd0.2 as ⟨t0, ht0⟩
  step as ⟨a0, ha0e⟩
  have ha0 := hr.a 0 (by omega)
  rw [← idx' _ 0 a0 (by scalar_tac) ha0e] at ha0
  step with mul_RV a0 _ _ _ ha0.2 hr.nu.2 as ⟨t1, ht1⟩
  step with mul_RV t1 d1 _ _ ht1.2 hd1.2 as ⟨t2, ht2⟩
  step with add_RV t0 t2 _ _ ht0 ht2 as ⟨t3, ht3⟩
  have ht3 : RV t3 (ct0 s) := ht3
  apply spec_bind (fold_terms_spec s p { commitments := c1, scalars := sc2, len := 0#usize } pf tp
    inv fp t3 n un hsn hn1 hn25 hun hr.nu (fun i hi => hinv i (by omega)) hfp hr.a hr.fold ht3
    hS2 hC1)
  rintro ⟨⟨k1, bc⟩, cl1⟩ ⟨hk1, hbc, hS3, hC3⟩
  dsimp only at hk1 hbc hS3 hC3
  simp only [uncurry_apply_pair]
  step as ⟨bd, hbd⟩
  have hbd : bd.val = U s + s.n := by omega
  apply spec_bind (Pₘ := fun (x : Option reference_transcript.ZkProof ×
      reference_shplemini.BatchOpeningClaim × U4 × Usize) => x.1 = pf.zk ∧
        SDone s x.2.1.scalars (B s) ∧ CDone s p x.2.1.commitments (B s) ∧ RV x.2.2.1 (ct s) ∧
        x.2.2.2.val = B s)
  · rcases hpz : pf.zk with _ | z
    · have hz : s.zk = false := by rw [hr.zk, hpz]; rfl
      apply (spec_ok _).mpr
      refine ⟨rfl, by rw [B_false s hz]; exact hS3, by rw [B_false s hz]; exact hC3, ?_,
        by rw [B_false s hz]; exact hbd⟩
      unfold ct; rw [ite_eq_right (by rw [hz]; decide)]; exact hk1
    · have hz : s.zk = true := by rw [hr.zk, hpz]; rfl
      obtain ⟨-, -, hlib, -, hL⟩ := hr.zkp z hpz
      have hbz : batchSize s = foldEnd s + 2 := by unfold batchSize; rw [hz]; rfl
      dsimp only
      apply spec_bind (libra_terms_spec s p cl1 z tp inv (bc, k1) bd fe hz h1 h25 hbd hfe hr.nu
        (fun i hi => hinv i (by omega)) hL hlib hbc hk1 hS3 hC3)
      rintro ⟨k2, cl2⟩ ⟨hk2, hS4, hC4⟩
      dsimp only at hk2 hS4 hC4
      simp only [uncurry_apply_pair, reference_shplemini.LIBRA_COMMITMENTS]
      step as ⟨b2, hb2⟩
      refine ⟨by rw [B_true s hz]; exact hS4, by rw [B_true s hz]; exact hC4, ?_,
        by rw [B_true s hz]; omega⟩
      unfold ct; rw [ite_eq_left hz]; exact hk2
  rintro ⟨o2, cl2, k2, b⟩ ⟨ho2', hS4, hC4, hk2, hb⟩
  dsimp only at ho2' hS4 hC4 hk2 hb
  have hB := B_le s h25
  have hb67 : b.val < (67#usize).val := by simp; omega
  subst ho2'
  simp only [uncurry_apply_pair, generator_eq, index_mut_ok _ _ hb67, bind_ok]
  have hclaim : claim s p = if s.zk then
      match Consistency.refOutcome s.L s.R s.u s.le s.n with
      | .Accept => .ok (terms s p)
      | .GeminiChallengeInSubgroup => .error .GeminiChallengeInSubgroup
      | .ConsistencyCheckFailed => .error .ConsistencyCheckFailed
    else .ok (terms s p) := by
    unfold claim
    rw [ite_eq_right (by push Not; omega), ite_eq_right hden]
    by_cases hz : s.zk = true
    · rw [ite_eq_left hz, ite_eq_left hz]
      cases Consistency.refOutcome s.L s.R s.u s.le s.n <;> rfl
    · rw [ite_eq_right hz, ite_eq_right hz]
  have hzk := hr.zk
  rcases hpz : pf.zk with _ | z
  · rw [hpz] at hzk
    dsimp only
    step as ⟨i4, hi4⟩
    step as ⟨c3, hc3⟩
    step as ⟨sc3, hsc3⟩
    step with ref_msm_size_spec s _ hzk n hn25 hsn as ⟨m, hm⟩
    unfold RefClaim
    rw [hclaim, ite_eq_right (by rw [hzk]; simp)]
    obtain ⟨hA, hB'⟩ := done_last s p cl2.scalars cl2.commitments h1 h25 b i4 hb (by omega) hS4 hC4
      k2 tp.shplonk_z hk2 hr.z
    exact ⟨_, rfl, hm, by rw [hsc3]; exact hA, by rw [hc3, hr.kzg]; exact hB'⟩
  · rw [hpz] at hzk
    have hz : s.zk = true := hzk
    dsimp only
    step with consistency_ref s p pf vk tp hr z hpz n hn25 hsn as ⟨res, hres⟩
    rw [ite_eq_left hz] at hclaim
    cases hout : Consistency.refOutcome s.L s.R s.u s.le s.n
    · rw [hout] at hres hclaim
      subst hres
      simp only [consRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step as ⟨i4, hi4⟩
      step as ⟨c3, hc3⟩
      step as ⟨sc3, hsc3⟩
      step with ref_msm_size_spec s _ hzk n hn25 hsn as ⟨m, hm⟩
      unfold RefClaim
      rw [hclaim]
      obtain ⟨hA, hB'⟩ := done_last s p cl2.scalars cl2.commitments h1 h25 b i4 hb (by omega) hS4
        hC4 k2 tp.shplonk_z hk2 hr.z
      exact ⟨_, rfl, hm, by rw [hsc3]; exact hA, by rw [hc3, hr.kzg]; exact hB'⟩
    all_goals
      rw [hout] at hres hclaim
      subst hres
      simp only [consRes, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      apply (spec_ok _).mpr
      unfold RefClaim
      rw [hclaim]

end Shplemini
