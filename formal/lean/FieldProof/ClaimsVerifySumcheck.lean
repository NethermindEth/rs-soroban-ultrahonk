import FieldProof.SumcheckLoopRef
import FieldProof.ClaimsRelations
/-! The core's `verify_sumcheck`, with the relations inside, accepts exactly when the field
model does. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Full

open Sumcheck Sumcheck.Loop Rel Rel.Core
open Claims (U4)

abbrev Tp := ultrahonk_core.types.Transcript

/-- The Libra challenge of `tp` in the field. -/
def lcF (tp : Tp) : Option F := tp.libra_challenge.map fv

/-- The round model of the stage: target and pow after `n` rounds. -/
def M (rows : Array (Array A9 9#usize) 25#usize) (ls : A9) (tp : Tp) (n : ℕ) :
    Option (F × F) :=
  roundsModel (width (lcF tp).isSome) (Yc rows) (Uc tp.sumcheck_u_challenges)
    (Uc tp.gate_challenges) (t0 (pv ls) (lcF tp)) n

/-- develop's relation sum at pow `x`. -/
def S (p : Array A9 41#usize) (tp : Tp) (x : F) : F :=
  devSum (fun k => fv (p.val[k]!)) (paramsOf tp.rel_params) (fun k => fv (tp.alphas.val[k]!)) x

/-- develop accepts: `log_n` in range, every round passes, and the adjusted relation sum at the
pow evaluation is the last round target. -/
def Accepts (rows : Array (Array A9 9#usize) 25#usize) (p : Array A9 41#usize) (ls le : A9)
    (tp : Tp) (n : ℕ) : Prop :=
  ¬(n = 0 ∨ 25 < n) ∧ ∃ t x, M rows ls tp n = some (t, x) ∧
    grandO (Uc tp.sumcheck_u_challenges) n (S p tp x) (fv le) (lcF tp) = t

/-- Every input of the stage is a kernel operand. -/
structure Ins (rows : Array (Array A9 9#usize) 25#usize) (p : Array A9 41#usize) (ls le : A9)
    (tp : Tp) : Prop where
  rows : RowsValid rows
  p : ∀ k < 41, Valid (p.val[k]!)
  ls : Valid ls
  le : Valid le
  u : ChValid tp.sumcheck_u_challenges
  g : ChValid tp.gate_challenges
  al : ∀ k < 30, Valid (tp.alphas.val[k]!)
  rp : Valid tp.rel_params.eta ∧ Valid tp.rel_params.rom_logup_gamma ∧
    Valid tp.rel_params.beta ∧ Valid tp.rel_params.gamma ∧
    Valid tp.rel_params.public_inputs_delta
  lc : ∀ c, tp.libra_challenge = some c → Valid c

theorem rpv (tp : Tp) (h : Valid tp.rel_params.eta ∧ Valid tp.rel_params.rom_logup_gamma ∧
    Valid tp.rel_params.beta ∧ Valid tp.rel_params.gamma ∧
    Valid tp.rel_params.public_inputs_delta) : RPV tp.rel_params (paramsOf tp.rel_params) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨⟨h0, rfl⟩, ⟨h1, rfl⟩, ⟨h2, rfl⟩, ⟨h3, rfl⟩, ⟨h4, rfl⟩⟩

/-- The core's `verify_sumcheck` accepts exactly when develop does, and rejects only with
`SumcheckFailed`. -/
theorem core_verify_spec (n : Usize) (rows : Array (Array A9 9#usize) 25#usize)
    (p : Array A9 41#usize) (ls le : A9) (tp : Tp) (h : Ins rows p ls le tp) :
    ultrahonk_core.sumcheck.verify_sumcheck n rows p ls le tp ⦃ res =>
      (res = .Ok () ↔ Accepts rows p ls le tp n.val) ∧
        ∀ e, res = .Err e → e = .SumcheckFailed ⦄ := by
  unfold ultrahonk_core.sumcheck.verify_sumcheck
  apply spec_bind (verify_rounds_spec n rows _ _ h.rows h.u h.g ls h.ls _ h.lc)
  intro r hr
  unfold VerifyRoundsPost at hr
  rcases r with ⟨t, x⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    by_cases hrange : n.val = 0 ∨ 25 < n.val
    · rw [ite_eq_left hrange] at hr; cases hr
    rw [ite_eq_right hrange] at hr
    obtain ⟨ht, hx, hM⟩ := hr
    have hn25 : n.val ≤ 25 := by omega
    apply spec_bind (core_spec p tp.rel_params tp.alphas x _ _ _ (fv x)
      (fun k hk => ⟨h.p k hk, rfl⟩) (rpv tp h.rp) (fun k hk => ⟨h.al k hk, rfl⟩)
      ⟨hx, rfl⟩)
    rintro s ⟨hs, es⟩
    apply spec_mono (verify_final_spec n hn25 _ h.u t s le ht hs h.le _ h.lc)
    intro fin hfin
    have hM' : M rows ls tp n.val = some (pv t, fv x) := hM
    rcases fin with _ | e
    · simp only at hfin
      refine ⟨⟨fun _ => ⟨hrange, pv t, fv x, hM', ?_⟩, fun _ => rfl⟩,
        (fun e' he => by cases he)⟩
      rw [← hfin, es]; rfl
    · simp only at hfin
      have hna : ¬ Accepts rows p ls le tp n.val := by
        rintro ⟨-, t', x', hM'', hg⟩
        rw [hM'] at hM''
        simp only [Option.some.injEq, Prod.mk.injEq] at hM''
        obtain ⟨rfl, rfl⟩ := hM''
        exact hfin.2 (by rw [es]; exact hg)
      exact ⟨⟨(fun hc => by cases hc), fun ha => absurd ha hna⟩,
        (fun e' he => by cases he; exact hfin.1)⟩
  · apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) e)
    rintro cf rfl
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    apply (spec_ok _).mpr
    have hnot : ¬ Accepts rows p ls le tp n.val := by
      rintro ⟨hrange, t, x, hM, -⟩
      rw [ite_eq_right hrange] at hr
      unfold RoundsPost at hr
      have : M rows ls tp n.val = none := hr.2
      rw [this] at hM; cases hM
    refine ⟨⟨(fun hc => by cases hc), fun ha => absurd ha hnot⟩, fun e' he => ?_⟩
    cases he
    by_cases hrange : n.val = 0 ∨ 25 < n.val
    · rw [ite_eq_left hrange] at hr; cases hr; rfl
    · rw [ite_eq_right hrange] at hr; exact hr.1

end Sumcheck.Full

open Sumcheck.Full
