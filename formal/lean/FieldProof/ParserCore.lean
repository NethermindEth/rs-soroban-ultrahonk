import FieldProof.ParserModel
import FieldProof.PublicInputsCore
/-! Specs of the reads of `ultrahonk_core::proof::Reader`: each takes the next words of the
proof and checks them against the model of `ParserDefs`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)

open PublicInputs (bytes beAcc beAcc_lt beAcc_32)
open Rel.Core (FV)

theorem fes : ultrahonk_core.types.FIELD_ELEMENT_SIZE = 32#usize := by
  unfold ultrahonk_core.types.FIELD_ELEMENT_SIZE; rfl

/-- `word` reads word `o` of the proof. -/
theorem word_spec (rd : ultrahonk_core.proof.Reader) (pf : Slice U8) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 1) ≤ pf.length) :
    ultrahonk_core.proof.Reader.word rd pf ⦃ w rd' =>
      w.val = seg pf.val o 1 ∧ rd'.pos.val = 32 * (o + 1) ⦄ := by
  unfold ultrahonk_core.proof.Reader.word
  rw [fes]
  step as ⟨i, hi⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  have hlen : s.len = 32#usize := by
    apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; scalar_tac
  rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hlen]
  simp only [bind_ok, core.result.Result.unwrap]
  simp only [WP.spec_ok, uncurry']
  have hpl : pf.length = pf.val.length := rfl
  refine ⟨?_, by omega⟩
  rw [Array.from_val, hs, hi, hp]
  simp only [seg, List.slice]
  congr 1; omega

/-- Word `k` of 32 big-endian bytes is below `2^64`. -/
theorem beWord_lt (w : Array U8 32#usize) (k : ℕ) : Sumcheck.beWord w k < 2^64 := by
  have hb : ∀ j : ℕ, ((w.val[j]!) : U8).val < 256 := fun j => by scalar_tac
  simp only [Sumcheck.beWord]
  have := hb (24 - 8 * k); have := hb (24 - 8 * k + 1); have := hb (24 - 8 * k + 2)
  have := hb (24 - 8 * k + 3); have := hb (24 - 8 * k + 4); have := hb (24 - 8 * k + 5)
  have := hb (24 - 8 * k + 6); have := hb (24 - 8 * k + 7)
  omega

/-- `is_below v m` holds exactly when the number of `v` is below that of the words `m`. -/
theorem is_below_spec (v : Array U8 32#usize) (m : Array U64 4#usize) (M : ℕ)
    (hM : M = (m.val[0]!).val + (m.val[1]!).val * 2^64 + (m.val[2]!).val * 2^128
      + (m.val[3]!).val * 2^192) :
    ultrahonk_core.proof.is_below v m ⦃ b => (b = true ↔ Consistency.Core.beNum v < M) ⦄ := by
  unfold ultrahonk_core.proof.is_below
  step with Sumcheck.be_words_spec v as ⟨w, hw⟩
  have h0 := hw 0 (by omega); have h1 := hw 1 (by omega)
  have h2 := hw 2 (by omega); have h3 := hw 3 (by omega)
  have b0 := beWord_lt v 0; have b1 := beWord_lt v 1
  have b2 := beWord_lt v 2; have b3 := beWord_lt v 3
  have hn : Consistency.Core.beNum v = Sumcheck.beWord v 0 + Sumcheck.beWord v 1 * 2^64
      + Sumcheck.beWord v 2 * 2^128 + Sumcheck.beWord v 3 * 2^192 := rfl
  rw [hn]
  obtain ⟨M0, m0⟩ : ∃ x, x = (m.val[0]!).val := ⟨_, rfl⟩
  obtain ⟨M1, m1⟩ : ∃ x, x = (m.val[1]!).val := ⟨_, rfl⟩
  obtain ⟨M2, m2⟩ : ∃ x, x = (m.val[2]!).val := ⟨_, rfl⟩
  obtain ⟨M3, m3⟩ : ∃ x, x = (m.val[3]!).val := ⟨_, rfl⟩
  rw [← m0, ← m1, ← m2, ← m3] at hM
  have c0 : M0 < 2^64 := by rw [m0]; scalar_tac
  have c1 : M1 < 2^64 := by rw [m1]; scalar_tac
  have c2 : M2 < 2^64 := by rw [m2]; scalar_tac
  have c3 : M3 < 2^64 := by rw [m3]; scalar_tac
  rw [hM]
  step as ⟨a3, ha3⟩
  step as ⟨d3, hd3⟩
  rw [getElem!_pos _ _ (by scalar_tac)] at h3 m3
  rw [← ha3] at h3; rw [← hd3] at m3
  split
  · rename_i hne
    simp only [spec_ok, decide_eq_true_eq]
    have : a3.val ≠ d3.val := fun h => by simp [UScalar.eq_of_val_eq h] at hne
    scalar_tac
  · rename_i heq3
    have e3 : a3.val = d3.val := by simpa using heq3
    step as ⟨a2, ha2⟩
    step as ⟨d2, hd2⟩
    rw [getElem!_pos _ _ (by scalar_tac)] at h2 m2
    rw [← ha2] at h2; rw [← hd2] at m2
    split
    · rename_i hne
      simp only [spec_ok, decide_eq_true_eq]
      have : a2.val ≠ d2.val := fun h => by simp [UScalar.eq_of_val_eq h] at hne
      scalar_tac
    · rename_i heq2
      have e2 : a2.val = d2.val := by simpa using heq2
      step as ⟨a1, ha1⟩
      step as ⟨d1, hd1⟩
      rw [getElem!_pos _ _ (by scalar_tac)] at h1 m1
      rw [← ha1] at h1; rw [← hd1] at m1
      split
      · rename_i hne
        simp only [spec_ok, decide_eq_true_eq]
        have : a1.val ≠ d1.val := fun h => by simp [UScalar.eq_of_val_eq h] at hne
        scalar_tac
      · rename_i heq1
        have e1 : a1.val = d1.val := by simpa using heq1
        step as ⟨a0, ha0⟩
        step as ⟨d0, hd0⟩
        rw [getElem!_pos _ _ (by scalar_tac)] at h0 m0
        rw [← ha0] at h0; rw [← hd0] at m0
        simp only [decide_eq_true_eq]
        scalar_tac

/-- `is_below v P_WORDS` holds exactly when the number of `v` is below `pB`. -/
theorem fp_below_spec (v : Array U8 32#usize) :
    ultrahonk_core.proof.is_below v ultrahonk_core.proof.P_WORDS
      ⦃ b => (b = true ↔ Consistency.Core.beNum v < pB) ⦄ := by
  apply is_below_spec
  unfold pB ultrahonk_core.proof.P_WORDS
  rfl

/-- `checked_point` with `HostLog`: `x || y` when both coordinates are below `pB` and the
point is not in `bad`. -/
theorem checked_point_spec (h : host_log.HostLog) (x y : Array U8 32#usize) :
    ultrahonk_core.proof.checked_point host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64 h x y
      ⦃ o => match o with
      | some p => p.val = x.val ++ y.val ∧ Good h.bad (x.val ++ y.val)
      | none => ¬ Good h.bad (x.val ++ y.val) ⦄ := by
  unfold ultrahonk_core.proof.checked_point
  simp only [good_append]
  step with fp_below_spec x as ⟨b, hb⟩
  split
  · step with fp_below_spec y as ⟨b1, hb1⟩
    split
    · apply spec_mono (host_point_spec h x y (hb.mp (by assumption)) (hb1.mp (by assumption)))
      intro o ho
      split <;> simp_all
    · simp only [spec_ok]; simp_all
  · simp only [spec_ok]; simp_all

/-- `g1` with `HostLog` reads words `o` and `o + 1`: the point `x || y` when the host
accepts it, otherwise `InvalidPoint`. -/
theorem g1_spec (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader) (pf : Slice U8)
    (o : ℕ) (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 2) ≤ pf.length) :
    ultrahonk_core.proof.Reader.g1 host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64
      rd pf h ⦃ res rd' =>
      rd'.pos.val = 32 * (o + 2) ∧
      match res with
      | .Ok p => p.val = seg pf.val o 2 ∧ Good h.bad (seg pf.val o 2)
      | .Err e => e = .InvalidPoint ∧ ¬ Good h.bad (seg pf.val o 2) ⦄ := by
  unfold ultrahonk_core.proof.Reader.g1
  step with word_spec rd pf o hp (by omega) as ⟨x, rd1, hx, hp1⟩
  step with word_spec rd1 pf (o + 1) hp1 (by omega) as ⟨y, rd2, hy, hp2⟩
  have hs : x.val ++ y.val = seg pf.val o 2 := by rw [hx, hy, Tx.seg_append]
  step with checked_point_spec h x y as ⟨q, hq⟩
  rw [hs] at hq
  split <;> simp_all

/-- `points` reads `count` points from word `o` into the first entries of `out`. -/
theorem points_spec {N : Usize} (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader)
    (pf : Slice U8) (out : Array (Array U8 64#usize) N) (count : Usize) (o : ℕ)
    (hc : count.val ≤ N.val) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 2 * count.val) ≤ pf.length) :
    ultrahonk_core.proof.Reader.points host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64
      rd pf h out count ⦃ res rd' out' =>
      match res with
      | .Ok () => Pts h.bad pf.val o count.val ∧ rd'.pos.val = 32 * (o + 2 * count.val) ∧
          (∀ k < count.val, (out'.val[k]!).val = seg pf.val (o + 2 * k) 2) ∧
          (∀ k, count.val ≤ k → out'.val[k]! = out.val[k]!)
      | .Err e => e = .InvalidPoint ∧ ¬ Pts h.bad pf.val o count.val ⦄ := by
  unfold ultrahonk_core.proof.Reader.points ultrahonk_core.proof.Reader.points_loop
  apply loop.spec_decr_nat
    (measure := fun (st : ultrahonk_core.proof.Reader × Array (Array U8 64#usize) N × Usize) =>
      count.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ count.val ∧ st.1.pos.val = 32 * (o + 2 * st.2.2.val) ∧
      Pts h.bad pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, (st.2.1.val[k]!).val = seg pf.val (o + 2 * k) 2) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = out.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hpts, hv, hrest⟩
    unfold ultrahonk_core.proof.Reader.points_loop.body
    dsimp only at hi hp1 hpts hv hrest ⊢
    split
    · step as ⟨slot, back, hslot, hback⟩
      step with g1_spec h rd1 pf (o + 2 * i.val) (by rw [hp1]) (by scalar_tac)
        as ⟨res, rd2, hp2, hres⟩
      split
      · rename_i q
        obtain ⟨hq, hg⟩ := hres
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hpts k hki
          · rw [show k = i.val by omega]; exact hg
        · intro k hk
          rw [hback]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hq
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hback, get_set_ne _ _ _ _ (by omega)]
          exact hrest k (by omega)
      · obtain ⟨he, hn⟩ := hres
        simp only [spec_ok]
        exact ⟨he, fun hc' => hn (hc' i.val (by scalar_tac))⟩
    · have : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hpts hv hrest
      exact ⟨hpts, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun k _ => rfl⟩

/-- Reduces a `?` on `Ok`. -/
macro "bok" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok])

/-- Reduces a `?` on `Err` and the stage's return. -/
macro "berr" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok, uncurry'])

abbrev HC := host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64

end Parser
