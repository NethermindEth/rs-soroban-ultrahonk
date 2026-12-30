import FieldProof.SumcheckStageRef
/-! The whole sumcheck stage: `ultrahonk_core::verify::sumcheck` and develop's
`verify_sumcheck`, on proofs and challenges of equal values, both accept or both reject with
`SumcheckFailed`. Neither function takes a host, so the stage reads no answer, makes no call and
requests no hint: any two logs that differ at most in hints stay as they are. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Stage

open Sumcheck.Loop
open Claims (U4)
open Rel (RV)

/-- The core's `a` is a kernel operand and the reference's `b` holds the same field element. -/
def SameFr (a : A9) (b : U4) : Prop := Valid a ∧ RV b (fv a)

/-- `SameFr` for a core value in plain form. -/
def SamePlain (a : A9) (b : U4) : Prop := Valid a ∧ RV b (pv a)

/-- Both proofs and both transcripts are ZK with equal Libra values, or none is. -/
def SameLibra {P : Type} (z : Option (ultrahonk_core.proof.ZkProof P))
    (z' : Option reference_transcript.ZkProof) (c : Option A9) (c' : Option U4) : Prop :=
  match z, z', c, c' with
  | none, none, none, none => True
  | some z, some z', some c, some c' =>
    SamePlain z.libra_sum z'.libra_sum ∧ SameFr z.libra_evaluation z'.libra_evaluation ∧
      SameFr c c'
  | _, _, _, _ => False

/-- What sumcheck reads from the parser and the transcript holds equal values on both sides. -/
structure SameIns {P : Type} (pf : ultrahonk_core.proof.Proof P) (tp : Full.Tp)
    (pf' : reference_transcript.Proof) (tp' : reference_transcript.Transcript) : Prop where
  rows : ∀ i < 25, ∀ k < 9, SamePlain ((pf.sumcheck_univariates.val[i]!).val[k]!)
    ((pf'.sumcheck_univariates.val[i]!).val[k]!)
  e : ∀ k < 41, SameFr (pf.sumcheck_evaluations.val[k]!) (pf'.sumcheck_evaluations.val[k]!)
  u : ∀ i < 25, SameFr (tp.sumcheck_u_challenges.val[i]!) (tp'.sumcheck_u_challenges.val[i]!)
  g : ∀ i < 25, SameFr (tp.gate_challenges.val[i]!) (tp'.gate_challenges.val[i]!)
  al : ∀ k < 30, SameFr (tp.alphas.val[k]!) (tp'.alphas.val[k]!)
  eta : SameFr tp.rel_params.eta tp'.rel_params.eta
  rlg : SameFr tp.rel_params.rom_logup_gamma tp'.rel_params.rom_logup_gamma
  beta : SameFr tp.rel_params.beta tp'.rel_params.beta
  gamma : SameFr tp.rel_params.gamma tp'.rel_params.gamma
  pid : SameFr tp.rel_params.public_inputs_delta tp'.rel_params.public_inputs_delta
  libra : SameLibra pf.zk pf'.zk tp.libra_challenge tp'.libra_challenge

/-- The reference's inputs are in range. -/
theorem SameIns.ref {P : Type} {pf : ultrahonk_core.proof.Proof P} {tp : Full.Tp}
    {pf' : reference_transcript.Proof} {tp' : reference_transcript.Transcript}
    (h : SameIns pf tp pf' tp') : RefIns pf' tp' where
  rows i hi k hk := (h.rows i hi k hk).2.1
  e k hk := (h.e k hk).2.1
  u i hi := (h.u i hi).2.1
  g i hi := (h.g i hi).2.1
  al k hk := (h.al k hk).2.1
  rp := ⟨h.eta.2.1, h.rlg.2.1, h.beta.2.1, h.gamma.2.1, h.pid.2.1⟩
  zk := by
    have := h.libra
    unfold SameLibra at this
    split at this <;> simp_all

set_option maxHeartbeats 1000000 in
/-- Each subrelation reads entities below 41. -/
theorem slot_congr (P P' : ℕ → F) (R : Rel.Params) (D : F) (hP : ∀ k < 41, P k = P' k)
    (j : ℕ) (hj : j < 31) : Rel.slot P R D j = Rel.slot P' R D j := by
  interval_cases j <;>
    simp only [Rel.slot, Rel.perm0, Rel.permNum, Rel.permDen, Rel.perm1, Rel.perm2, Rel.lookup3,
      Rel.lookup4, Rel.lookup5, Rel.lookupTerm, Rel.tableTerm, Rel.arith6, Rel.arith7, Rel.ell12,
      Rel.ell13, Rel.xAdd, Rel.yAdd, Rel.xDouble, Rel.yDouble, Rel.mem14, Rel.mem15, Rel.mem16,
      Rel.mem17, Rel.mem18, Rel.mem19, Rel.prc, Rel.omid, Rel.imono, Rel.ngat, Rel.rom20,
      Rel.rom21, Rel.nnf22, Rel.ext, Rel.extV, Rel.int, Rel.intSum, hP, Nat.reduceLT,
      Nat.reduceAdd]

/-- The relation sum reads entities below 41 and alphas below 30. -/
theorem devSum_congr (P P' : ℕ → F) (R : Rel.Params) (A A' : ℕ → F) (D : F)
    (hP : ∀ k < 41, P k = P' k) (hA : ∀ k < 30, A k = A' k) :
    Rel.devSum P R A D = Rel.devSum P' R A' D := by
  unfold Rel.devSum
  have hs : ∀ k ∈ Finset.range 30,
      Rel.slot P R D (k + 1) * A k = Rel.slot P' R D (k + 1) * A' k := fun k hk => by
    have hk := Finset.mem_range.mp hk
    rw [slot_congr P P' R D hP (k + 1) (by omega), hA k hk]
  rw [slot_congr P P' R D hP 0 (by omega), Finset.sum_congr rfl hs]

/-- The core accepts exactly when develop does. -/
theorem accepts_iff {P : Type} (pf : ultrahonk_core.proof.Proof P) (tp : Full.Tp)
    (pf' : reference_transcript.Proof) (tp' : reference_transcript.Transcript)
    (h : SameIns pf tp pf' tp') (ls le : A9) (hls : pv ls = lsR pf') (hle : fv le = leR pf')
    (hlc : Full.lcF tp = lcR tp') (n : ℕ) :
    Full.Accepts pf.sumcheck_univariates pf.sumcheck_evaluations ls le tp n ↔
      AcceptsR pf' tp' n := by
  unfold Full.Accepts AcceptsR
  refine and_congr_right fun hn => ?_
  have hM : Full.M pf.sumcheck_univariates ls tp n = MR pf' tp' n := by
    unfold Full.M MR
    rw [hls, hlc]
    exact roundsModel_congr _ (width_le _) _ _ _ _ _ _ _ n fun i hi =>
      ⟨fun k hk => (h.rows i (by omega) k hk).2.2.symm, (h.u i (by omega)).2.2.symm,
        (h.g i (by omega)).2.2.symm⟩
  have hS : ∀ x, Full.S pf.sumcheck_evaluations tp x = SR pf' tp' x := by
    intro x
    unfold Full.S SR
    rw [show Rel.paramsOf tp.rel_params = paramsR tp'.rel_params by
      unfold Rel.paramsOf paramsR
      rw [h.eta.2.2, h.rlg.2.2, h.beta.2.2, h.gamma.2.2, h.pid.2.2]]
    exact devSum_congr _ _ _ _ _ x (fun k hk => (h.e k hk).2.2.symm)
      fun k hk => (h.al k hk).2.2.symm
  have hG : ∀ s, grandO (Uc tp.sumcheck_u_challenges) n s (fv le) (Full.lcF tp) =
      grandO (Ur tp'.sumcheck_u_challenges) n s (leR pf') (lcR tp') := by
    intro s
    rw [hle, hlc]
    unfold grandO
    rw [rdp_congr (Uc tp.sumcheck_u_challenges) (Ur tp'.sumcheck_u_challenges) n
      fun i hi => (h.u i (by omega)).2.2.symm]
  simp only [hM, hS, hG]

/-- The core's `sumcheck` accepts exactly when develop does, and rejects only with
`SumcheckFailed`. -/
theorem core_sumcheck_spec {P : Type} (pf : ultrahonk_core.proof.Proof P) (tp : Full.Tp)
    (pf' : reference_transcript.Proof) (tp' : reference_transcript.Transcript)
    (h : SameIns pf tp pf' tp') (n : Usize) :
    ultrahonk_core.verify.sumcheck pf tp n ⦃ res =>
      (res = .Ok () ↔ AcceptsR pf' tp' n.val) ∧ ∀ e, res = .Err e → e = .SumcheckFailed ⦄ := by
  unfold ultrahonk_core.verify.sumcheck
  have hl := h.libra
  apply spec_bind (Pₘ := fun q => Valid q.1 ∧ Valid q.2 ∧ pv q.1 = lsR pf' ∧
    fv q.2 = leR pf' ∧ Full.lcF tp = lcR tp' ∧ ∀ c, tp.libra_challenge = some c → Valid c)
  · unfold SameLibra at hl
    unfold lsR leR Full.lcF lcR
    split at hl
    · rename_i h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      simp only [spec_ok]
      obtain ⟨hv, h0⟩ := Consistency.Core.zero_o
      have hp : Valid ultrahonk_core.field.Plain.ZERO ∧
          pv ultrahonk_core.field.Plain.ZERO = 0 := by
        unfold ultrahonk_core.field.Plain.ZERO
        exact ⟨valid_ZERO.1, by unfold pv; rw [valid_ZERO.2]; simp⟩
      exact ⟨hp.1, hv, hp.2, h0, rfl, fun c hc => by cases hc⟩
    · rename_i h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      simp only [spec_ok]
      obtain ⟨hs, he, hc⟩ := hl
      exact ⟨hs.1, he.1, hs.2.2.symm, he.2.2.symm, by simp only [Option.map_some, hc.2.2],
        fun c' e => by cases e; exact hc.1⟩
    · exact hl.elim
  rintro ⟨ls, le⟩ ⟨vs, ve, hs, he, hc, vc⟩
  have hI : Full.Ins pf.sumcheck_univariates pf.sumcheck_evaluations ls le tp :=
    ⟨fun i hi k hk => (h.rows i hi k hk).1, fun k hk => (h.e k hk).1, vs, ve,
      fun i hi => (h.u i hi).1, fun i hi => (h.g i hi).1, fun k hk => (h.al k hk).1,
      ⟨h.eta.1, h.rlg.1, h.beta.1, h.gamma.1, h.pid.1⟩, vc⟩
  apply spec_mono (Full.core_verify_spec n _ _ ls le tp hI)
  rintro res ⟨h1, h2⟩
  exact ⟨h1.trans (accepts_iff pf tp pf' tp' h ls le hs he hc n.val), h2⟩

/-- Both accept, or both reject with `SumcheckFailed`. -/
def SameVerdict (a : core.result.Result Unit ultrahonk_core.CheckError)
    (b : core.result.Result Unit reference_error.VerifyError) : Prop :=
  match a, b with
  | .Ok (), .Ok () => True
  | .Err e, .Err e' => e = .SumcheckFailed ∧ e' = .SumcheckFailed
  | _, _ => False

/-- The sumcheck stage: on equal inputs, the core's `sumcheck` and develop's `verify_sumcheck`
give the same verdict. -/
theorem sumcheck_stage {P : Type} (pf : ultrahonk_core.proof.Proof P) (tp : Full.Tp)
    (pf' : reference_transcript.Proof) (tp' : reference_transcript.Transcript)
    (vk : reference_shplemini.VerificationKey) (n : Usize)
    (hn : n.val = vk.log_circuit_size.val) (h : SameIns pf tp pf' tp') :
    ultrahonk_core.verify.sumcheck pf tp n ⦃ a =>
      reference_sumcheck.verify_sumcheck pf' tp' vk ⦃ b => SameVerdict a b ⦄ ⦄ := by
  apply spec_mono (core_sumcheck_spec pf tp pf' tp' h n)
  rintro a ⟨ha, hae⟩
  apply spec_mono (ref_verify_spec pf' tp' vk h.ref)
  rintro b ⟨hb, hbe⟩
  rw [← hn] at hb
  unfold SameVerdict
  rcases a with ⟨⟩ | e <;> rcases b with ⟨⟩ | e' <;> simp only
  · exact absurd (hb.mpr (ha.mp rfl)) (by simp)
  · exact absurd (ha.mpr (hb.mp rfl)) (by simp)
  · exact ⟨hae e rfl, hbe e' rfl⟩

end Sumcheck.Stage
