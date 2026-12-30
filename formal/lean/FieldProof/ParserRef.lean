import FieldProof.ParserCore
/-! Specs of the reads of the reference parser `src/reference_proof.rs`, against the model of
`ParserDefs`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)

open Claims (U4)

/-- `from_xy x y` is `x || y`. -/
theorem from_xy_spec (x y : Array U8 32#usize) :
    reference_proof.from_xy x y ⦃ p => p.val = x.val ++ y.val ⦄ := by
  unfold reference_proof.from_xy reference_transcript.FIELD_ELEMENT_SIZE
  step*
  have hx : x.val.length = 32 := by simp
  have hy : y.val.length = 32 := by simp
  simp_all [List.setSlice!, Array.repeat]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

/-- `try_from_xy` with `HostLog`: `x || y` when both coordinates are below `pB` and the
point is not in `bad`. -/
theorem try_from_xy_spec (h : host_log.HostLog) (x y : Array U8 32#usize) :
    reference_proof.try_from_xy host_log.HostLog.Insts.Field_proofReference_proofCurveCheck h x y
      ⦃ res => match res with
      | .Ok p => p.val = x.val ++ y.val ∧ Good h.bad (x.val ++ y.val)
      | .Err _ => ¬ Good h.bad (x.val ++ y.val) ⦄ := by
  unfold reference_proof.try_from_xy
  simp only [good_append]
  step with fp_in_range_spec x as ⟨b, hb⟩
  split
  · step with fp_in_range_spec y as ⟨b1, hb1⟩
    split
    · step with from_xy_spec x y as ⟨p, hp⟩
      have hlt := join_lt x y p hp (hb.mp (by assumption)) (hb1.mp (by assumption))
      step with host_on_curve_spec h p hlt.1 hlt.2 as ⟨b2, hb2⟩
      rw [hp] at hb2
      split <;> simp_all
    · simp only [spec_ok]; simp_all
  · simp only [spec_ok]; simp_all

/-- The reference `g1` reads words `o` and `o + 1`: the point `x || y` when the host accepts
it, otherwise `InvalidPoint`. -/
theorem ref_g1_spec (h : host_log.HostLog) (rd : reference_transcript.Reader) (pf : Slice U8)
    (o : ℕ) (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 2) ≤ pf.length) :
    reference_proof.g1 host_log.HostLog.Insts.Field_proofReference_proofCurveCheck rd pf h
      ⦃ res rd' =>
      rd'.pos.val = 32 * (o + 2) ∧
      match res with
      | .Ok p => p.val = seg pf.val o 2 ∧ Good h.bad (seg pf.val o 2)
      | .Err e => e = .InvalidPoint ∧ ¬ Good h.bad (seg pf.val o 2) ⦄ := by
  unfold reference_proof.g1
  step with ref_word_spec rd pf o hp (by omega) as ⟨x, rd1, hx, hp1⟩
  step with ref_word_spec rd1 pf (o + 1) hp1 (by omega) as ⟨y, rd2, hy, hp2⟩
  have hs : x.val ++ y.val = seg pf.val o 2 := by rw [hx, hy, Tx.seg_append]
  step with try_from_xy_spec h x y as ⟨q, hq⟩
  rw [hs] at hq
  split <;> simp_all

abbrev HR := host_log.HostLog.Insts.Field_proofReference_proofCurveCheck

/-- `read_points` reads `count` points from word `o` into the first entries of `out`. -/
theorem read_points_spec {N : Usize} (h : host_log.HostLog) (rd : reference_transcript.Reader)
    (pf : Slice U8) (out : Array (Array U8 64#usize) N) (count : Usize) (o : ℕ)
    (hc : count.val ≤ N.val) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 2 * count.val) ≤ pf.length) :
    reference_proof.read_points HR rd pf h out count ⦃ res rd' out' =>
      match res with
      | .Ok () => Pts h.bad pf.val o count.val ∧ rd'.pos.val = 32 * (o + 2 * count.val) ∧
          (∀ k < count.val, (out'.val[k]!).val = seg pf.val (o + 2 * k) 2) ∧
          (∀ k, count.val ≤ k → out'.val[k]! = out.val[k]!)
      | .Err e => e = .InvalidPoint ∧ ¬ Pts h.bad pf.val o count.val ⦄ := by
  unfold reference_proof.read_points reference_proof.read_points_loop
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader × Array (Array U8 64#usize) N × Usize) =>
      count.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ count.val ∧ st.1.pos.val = 32 * (o + 2 * st.2.2.val) ∧
      Pts h.bad pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, (st.2.1.val[k]!).val = seg pf.val (o + 2 * k) 2) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = out.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hpts, hv, hrest⟩
    unfold reference_proof.read_points_loop.body
    dsimp only at hi hp1 hpts hv hrest ⊢
    split
    · step with ref_g1_spec h rd1 pf (o + 2 * i.val) (by rw [hp1]) (by scalar_tac)
        as ⟨res, rd2, hp2, hres⟩
      split
      · rename_i q
        obtain ⟨hq, hg⟩ := hres
        step as ⟨out2, hout2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hpts k hki
          · rw [show k = i.val by omega]; exact hg
        · intro k hk
          rw [hout2]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hq
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hout2, get_set_ne _ _ _ _ (by omega)]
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

end Parser
