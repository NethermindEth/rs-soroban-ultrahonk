import FieldProof.ShpleminiCoreClaim
import FieldProof.ShpleminiCoreMsm
/-! `ultrahonk_core::shplemini::verify_shplemini` on a `HostLog` follows the model's `run`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- The three ways the core's Shplemini step ends, from the log `log`:
1. `log_circuit_size` out of range or a zero denominator: `ShpleminiFailed`, `log` unchanged.
2. Otherwise it asks for one inverse hint, of the product of the denominators. A wrong hint:
   `ShpleminiFailed`, only `hints` changed.
3. A right hint: the model's `run`. An error changes only `hints`; the terms go to the host as
   one MSM call, whose answer is the result. -/
def StagePost (s : Scalars) (p : Points) (log : host_log.HostLog)
    (res : core.result.Result Point ultrahonk_core.CheckError) (log' : host_log.HostLog) : Prop :=
  if s.n = 0 ∨ 25 < s.n ∨ ∃ i < batchSize s, den s i = 0 then
    res = .Err .ShpleminiFailed ∧ log' = log
  else ∃ hints : alloc.vec.Vec (Array U64 4#usize),
    hints.val = log.hints.val ++ [wordsOf (∏ i ∈ Finset.range (batchSize s), den s i)] ∧
    if (∏ i ∈ Finset.range (batchSize s), den s i) * hint log ≠ 1 then
      res = .Err .ShpleminiFailed ∧ log' = { log with hints := hints }
    else match run s p with
      | .error e => res = .Err (coreErr e) ∧ log' = { log with hints := hints }
      | .ok ts => ∃ ps ss calls used, ps.val = ts.map (·.1) ∧
          ss.val = ts.map (fun t => wordsOf t.2) ∧
          calls.val = log.calls.val ++ [host_log.Call.G1Msm ps ss] ∧
          used.val = log.points_used.val + 1 ∧
          res = .Ok (log.answers.points.val.getD log.points_used.val zeroPoint) ∧
          log' = { log with hints := hints, calls := calls, points_used := used }

/-- The optimised Shplemini step, on inputs that hold the model's, from any log with room for
one more call, hint and point answer. -/
theorem verify_shplemini_spec (s : Scalars) (p : Points)
    (pf : ultrahonk_core.proof.Proof host_log.Bytes64) (vk : Array Point 28#usize)
    (tp : ultrahonk_core.types.Transcript) (hr : Rep s p pf vk tp) (lcs : U64)
    (hs : s.n = lcs.val) (log : host_log.HostLog) (hc : log.calls.val.length < Usize.max)
    (hh : log.hints.val.length < Usize.max) (hu : log.points_used.val < Usize.max) :
    ultrahonk_core.shplemini.verify_shplemini HI log pf lcs vk tp genPoint ⦃ res log' =>
      StagePost s p log res log' ⦄ := by
  unfold ultrahonk_core.shplemini.verify_shplemini
  apply spec_bind (claim_v s p pf vk tp hr lcs hs log hh)
  rintro ⟨r, log1⟩ hcl
  have hcl : ClaimPost s p log r log1 := hcl
  unfold ClaimPost at hcl
  dsimp only
  rcases r with c | e
  swap
  · have hp : StagePost s p log (.Err e) log1 := by
      unfold StagePost
      split at hcl
      · rename_i h
        rw [ite_eq_left h]; exact ⟨by cases hcl.1; rfl, hcl.2⟩
      · rename_i h
        rw [ite_eq_right h]
        obtain ⟨⟨hl, hw⟩, hcl⟩ := hcl
        refine ⟨log1.hints, hw, ?_⟩
        split at hcl
        · rename_i h1
          have h1' : (∏ i ∈ Finset.range (batchSize s), den s i) * hint log = 1 := h1
          rw [ite_eq_right (not_not.mpr h1')]
          unfold ClaimRes at hcl
          unfold run
          rcases hcm : claim s p with e' | ts
          · rw [hcm] at hcl
            exact ⟨by cases hcl; rfl, hl⟩
          · rw [hcm] at hcl
            obtain ⟨_, h', -⟩ := hcl; cases h'
        · rename_i h1
          rw [ite_eq_left (show (∏ i ∈ Finset.range (batchSize s), den s i) * hint log ≠ 1
            from h1)]
          exact ⟨by cases hcl; rfl, hl⟩
    apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) e)
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    apply spec_bind (Pₘ := fun x => x = core.result.Result.Err e) ((spec_ok _).mpr rfl)
    rintro _ rfl
    exact (spec_ok _).mpr hp
  split at hcl
  · exact absurd hcl.1 (by simp)
  rename_i hbad
  obtain ⟨⟨hl, hw⟩, hcl⟩ := hcl
  split at hcl
  swap
  · exact absurd hcl (by simp)
  rename_i h1
  have h1' : (∏ i ∈ Finset.range (batchSize s), den s i) * hint log = 1 := h1
  unfold ClaimRes at hcl
  rcases hcm : claim s p with e' | ts
  · rw [hcm] at hcl; cases hcl
  rw [hcm] at hcl
  obtain ⟨_, h', hf, hlen⟩ := hcl
  cases h'
  have hn : s.n ≤ 25 := by by_contra h; exact hbad (Or.inr (Or.inl (by omega)))
  have hsz : c.len.val ≤ 67 := by rw [hlen]; unfold msmSize; split <;> omega
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    host_log.Bytes64.Insts.CoreCloneClone.clone]
  change (Std.bind (ok (core.ops.control_flow.ControlFlow.Continue c)) _) ⦃ _ ⦄
  simp only [bind_ok]
  apply spec_bind (nonzero_v s p c (by rw [hlen]; exact hf) hsz _ _)
  rintro ⟨n, q1, q2⟩ ⟨hn', hq⟩
  have hk := kept_len s p c.len.val
  change (Std.bind (core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Point)) q1 { «end» := n }) _) ⦃ _ ⦄
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  step with prefix_v q1 n (by simp; omega) as ⟨P, hP, _, hP'⟩
  step with prefix_v q2 n (by simp; omega) as ⟨S, hS, _, hS'⟩
  apply spec_bind (g1_msm_v log1 (by rw [hl]; exact hc) (by rw [hl]; exact hu)
    (kept s p c.len.val) (by omega)
    (kept_pos s p _ (by rw [hlen]; unfold msmSize; split <;> omega)) P S (by omega) (by omega) (fun k t ht => by
      have hkn : k < n.val := by
        rw [hn']; exact (List.getElem?_eq_some_iff.mp ht).1
      rw [hP' k hkn, hS' k hkn]; exact hq k t ht))
  rintro ⟨a, log2⟩ ⟨ps, ss, calls, used, g1, g2, g3, g4, g5, g6⟩
  apply (spec_ok _).mpr
  show StagePost s p log (.Ok a) log2
  unfold StagePost
  rw [ite_eq_right hbad]
  refine ⟨log1.hints, hw, ?_⟩
  rw [ite_eq_right (not_not.mpr h1')]
  have hrun : run s p = .ok (kept s p c.len.val) := by
    unfold run; rw [hcm, claim_ok s p ts hcm, hlen]; rfl
  rw [hrun]
  rw [hl] at g3 g4 g5
  refine ⟨ps, ss, calls, used, g1, g2, g3, g4, by rw [g5], ?_⟩
  rw [g6]
  conv_lhs => rw [hl]

end Shplemini.Core
