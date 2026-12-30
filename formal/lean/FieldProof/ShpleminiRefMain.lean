import FieldProof.ShpleminiRefClaim
import FieldProof.ShpleminiRefMsm
import FieldProof.Negate
/-! The spec of the reference `verify_shplemini` in `src/reference_shplemini.rs`: from any
`HostLog` with room for one more call, the result is the model's `run`, and the log gains one
`G1Msm` call on success. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

abbrev HL := host_log.HostLog

/-- What develop's `verify_shplemini` does from `log`: it follows the model's `run` and requests
no hint. `P1` is the negated `kzg_quotient`. -/
def RefPost (s : Scalars) (p : Points) (log : HL)
    (res : core.result.Result (Point × Point) reference_error.VerifyError) (log' : HL) : Prop :=
  match run s p with
  | .error e => res = .Err e ∧ log' = log
  | .ok ts => ∃ ps ss calls used q, ps.val = ts.map (·.1) ∧
      ss.val = ts.map (fun t => wordsOf t.2) ∧
      calls.val = log.calls.val ++ [host_log.Call.G1Msm ps ss] ∧
      used.val = log.points_used.val + 1 ∧
      reference_shplemini.negate p.kzg = ok q ∧
      res = .Ok (log.answers.points.val.getD log.points_used.val zeroPoint, q) ∧
      log' = { log with calls := calls, points_used := used }

theorem ref_verify_shplemini_spec (s : Scalars) (p : Points) (pf : reference_transcript.Proof)
    (vk : reference_shplemini.VerificationKey) (tp : reference_transcript.Transcript)
    (hr : RepRef s p pf vk tp) (log : HL) (hc : log.calls.val.length < Usize.max)
    (hu : log.points_used.val < Usize.max) :
    reference_shplemini.verify_shplemini log pf vk tp ⦃ res log' => RefPost s p log res log' ⦄ := by
  unfold reference_shplemini.verify_shplemini
  step with batch_opening_claim_spec s p pf vk tp hr as ⟨res, hres⟩
  unfold RefClaim at hres
  rcases hcl : claim s p with e | ts
  · rw [hcl] at hres
    subst hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    apply (spec_ok _).mpr
    have hrun : run s p = .error e := by unfold run; rw [hcl]; rfl
    show RefPost s p log _ _
    unfold RefPost
    rw [hrun]
    exact ⟨rfl, rfl⟩
  · rw [hcl] at hres
    obtain ⟨c, hres, hm, hS, hC⟩ := hres
    subst hres
    have hrun : run s p = .ok (msmTerms s p) := by
      unfold run; rw [hcl, claim_ok s p ts hcl]; rfl
    have h25 : s.n ≤ 25 := by
      by_contra h
      unfold claim at hcl
      rw [ite_eq_left (Or.inr (by omega))] at hcl; cases hcl
    have hn : c.len.val ≤ 67 := by rw [hm, msmSize_eq]; have := B_le s h25; omega
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply spec_bind (g1_msm_spec s p log hc hu c.commitments c.scalars c.len hm hn
      (by rw [hm]; exact hS) (by rw [hm]; exact hC))
    rintro ⟨p0, log1⟩ ⟨ps, ss, calls, used, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨q, hq, -⟩ := Negate.negate_log log1 pf.kzg_quotient
    simp only [uncurry_apply_pair, hq, bind_ok]
    apply (spec_ok _).mpr
    show RefPost s p log _ _
    unfold RefPost
    rw [hrun]
    exact ⟨ps, ss, calls, used, q, h1, h2, h3, h4, by rw [← hr.kzg]; exact hq, by rw [h5], h6⟩

end Shplemini
