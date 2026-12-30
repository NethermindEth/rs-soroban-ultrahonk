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

/-- `fr_is_canonical v` holds exactly when the number of `v` is below `r`. -/
theorem fr_is_canonical_spec (v : Array U8 32#usize) :
    ultrahonk_core.proof.fr_is_canonical v ⦃ b => (b = true ↔ Consistency.Core.beNum v < r) ⦄ := by
  unfold ultrahonk_core.proof.fr_is_canonical
  apply is_below_spec
  unfold r ultrahonk_core.proof.R_WORDS
  rfl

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

/-- `fr` reads word `o`: a scalar holding its number when that is below `r`, otherwise
`NonCanonicalField`. -/
theorem fr_spec (rd : ultrahonk_core.proof.Reader) (pf : Slice U8) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 1) ≤ pf.length) :
    ultrahonk_core.proof.Reader.fr rd pf ⦃ res rd' =>
      rd'.pos.val = 32 * (o + 1) ∧
      match res with
      | .Ok f => numAt pf.val o < r ∧ FV f (numAt pf.val o : Sumcheck.F)
      | .Err e => e = .NonCanonicalField ∧ ¬ numAt pf.val o < r ⦄ := by
  unfold ultrahonk_core.proof.Reader.fr
  step with word_spec rd pf o hp hl as ⟨w, rd1, hw, hp1⟩
  have hn := beNum_of_seg pf.val o w hw hl
  step with fr_is_canonical_spec w as ⟨b, hb⟩
  rw [hn] at hb
  split
  · step with PublicInputs.from_array_v w as ⟨f, hf⟩
    rw [hn] at hf
    exact ⟨hp1, hb.mp (by assumption), hf⟩
  · simp only [spec_ok]
    exact ⟨hp1, rfl, fun h => by simp_all⟩

/-- `Plain::from_array` of a word below `r` holds its number. -/
theorem plain_from_array_spec (w : Array U8 32#usize) (hw : Consistency.Core.beNum w < r) :
    ultrahonk_core.field.Plain.from_array w ⦃ p => Valid p ∧ value p = Consistency.Core.beNum w ⦄ := by
  unfold ultrahonk_core.field.Plain.from_array
  step with Sumcheck.from_be_bytes_spec w as ⟨l, hl, hv⟩
  have hlv : value l = Consistency.Core.beNum w := by rw [hv]; rfl
  step with is_canonical_spec l hl as ⟨b, hb⟩
  have : b = true := hb.mpr (by omega)
  subst this
  simp only [massert, ite_true, bind_ok, spec_ok]
  exact ⟨⟨hl, by have := Library.r_lt; omega⟩, hlv⟩

/-- `plain` reads word `o`: its number when below `r`, otherwise `NonCanonicalField`. -/
theorem plain_spec (rd : ultrahonk_core.proof.Reader) (pf : Slice U8) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 1) ≤ pf.length) :
    ultrahonk_core.proof.Reader.plain rd pf ⦃ res rd' =>
      rd'.pos.val = 32 * (o + 1) ∧
      match res with
      | .Ok p => numAt pf.val o < r ∧ Valid p ∧ value p = numAt pf.val o
      | .Err e => e = .NonCanonicalField ∧ ¬ numAt pf.val o < r ⦄ := by
  unfold ultrahonk_core.proof.Reader.plain
  step with word_spec rd pf o hp hl as ⟨w, rd1, hw, hp1⟩
  have hn := beNum_of_seg pf.val o w hw hl
  step with fr_is_canonical_spec w as ⟨b, hb⟩
  split
  · have hlt := hb.mp (by assumption)
    step with plain_from_array_spec w hlt as ⟨q, hq, hqv⟩
    rw [hn] at hlt hqv
    exact ⟨hp1, hlt, hq, hqv⟩
  · simp only [spec_ok]
    rw [hn] at hb
    exact ⟨hp1, rfl, fun h => by simp_all⟩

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

/-- `frs` reads `count` scalars from word `o` into the first entries of `out`. -/
theorem frs_spec {N : Usize} (rd : ultrahonk_core.proof.Reader) (pf : Slice U8)
    (out : Array ultrahonk_core.field.Fr N) (count : Usize) (o : ℕ) (hc : count.val ≤ N.val)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + count.val) ≤ pf.length) :
    ultrahonk_core.proof.Reader.frs rd pf out count ⦃ res rd' out' =>
      match res with
      | .Ok () => Canon pf.val o count.val ∧ rd'.pos.val = 32 * (o + count.val) ∧
          (∀ k < count.val, FV (out'.val[k]!) (numAt pf.val (o + k) : Sumcheck.F)) ∧
          (∀ k, count.val ≤ k → out'.val[k]! = out.val[k]!)
      | .Err e => e = .NonCanonicalField ∧ ¬ Canon pf.val o count.val ⦄ := by
  unfold ultrahonk_core.proof.Reader.frs ultrahonk_core.proof.Reader.frs_loop
  apply loop.spec_decr_nat
    (measure := fun (st : ultrahonk_core.proof.Reader × Array ultrahonk_core.field.Fr N × Usize) =>
      count.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ count.val ∧ st.1.pos.val = 32 * (o + st.2.2.val) ∧
      Canon pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, FV (st.2.1.val[k]!) (numAt pf.val (o + k) : Sumcheck.F)) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = out.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hcan, hv, hrest⟩
    unfold ultrahonk_core.proof.Reader.frs_loop.body
    dsimp only at hi hp1 hcan hv hrest ⊢
    split
    · step with fr_spec rd1 pf (o + i.val) (by rw [hp1]) (by scalar_tac) as ⟨res, rd2, hp2, hres⟩
      split
      · rename_i f
        obtain ⟨hlt, hf⟩ := hres
        step as ⟨out2, hout2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hcan k hki
          · rw [show k = i.val by omega]; exact hlt
        · intro k hk
          rw [hout2]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hf
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hout2, get_set_ne _ _ _ _ (by omega)]
          exact hrest k (by omega)
      · obtain ⟨he, hn⟩ := hres
        simp only [spec_ok]
        exact ⟨he, fun hc' => hn (hc' i.val (by scalar_tac))⟩
    · have : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hcan hv hrest
      exact ⟨hcan, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun k _ => rfl⟩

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

/-- `g1_into` reads a point at word `o` into `slot` when `zk`. -/
theorem g1_into_spec (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader) (pf : Slice U8)
    (zk : Bool) (slot : Array U8 64#usize) (o : ℕ) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 2 * z zk) ≤ pf.length) :
    ultrahonk_core.proof.Reader.g1_into HC rd pf h zk slot ⦃ res rd' slot' =>
      match res with
      | .Ok () => firstErr h.bad pf.val (opt zk [.p]) o = none ∧
          rd'.pos.val = 32 * (o + 2 * z zk) ∧ (zk = true → slot'.val = seg pf.val o 2)
      | .Err e => firstErr h.bad pf.val (opt zk [.p]) o = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.g1_into
  cases zk
  · simp [opt, fe_nil, hp, Tx.zb]
  · simp only [ite_true]
    step with g1_spec h rd pf o hp (by simpa [Tx.zb] using hl) as ⟨res, rd1, hp1, hres⟩
    rcases res with q | e
    · obtain ⟨hq, hg⟩ := hres
      simp [core.result.Result.Insts.CoreOpsTry.branch, opt, fe_p, hg, hp1, hq, Tx.zb]
    · obtain ⟨he, hg⟩ := hres
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, opt, fe_p, hg, he]

/-- `fr_into` reads a scalar at word `o` into `slot` when `zk`. -/
theorem fr_into_spec (bad : Slice (Array U8 64#usize)) (rd : ultrahonk_core.proof.Reader)
    (pf : Slice U8) (zk : Bool) (slot : ultrahonk_core.field.Fr) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + z zk) ≤ pf.length) :
    ultrahonk_core.proof.Reader.fr_into rd pf zk slot ⦃ res rd' slot' =>
      match res with
      | .Ok () => firstErr bad pf.val (opt zk [.s]) o = none ∧
          rd'.pos.val = 32 * (o + z zk) ∧
          (zk = true → FV slot' (numAt pf.val o : Sumcheck.F))
      | .Err e => firstErr bad pf.val (opt zk [.s]) o = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.fr_into
  cases zk
  · simp [opt, fe_nil, hp, Tx.zb]
  · simp only [ite_true]
    step with fr_spec rd pf o hp (by simpa [Tx.zb] using hl) as ⟨res, rd1, hp1, hres⟩
    rcases res with q | e
    · obtain ⟨hq, hg⟩ := hres
      simp [core.result.Result.Insts.CoreOpsTry.branch, opt, fe_s, hg, hp1, hq, Tx.zb]
    · obtain ⟨he, hg⟩ := hres
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, opt, fe_s, hg, he]

/-- `plain_into` reads a scalar at word `o`, held as decoded, into `slot` when `zk`. -/
theorem plain_into_spec (bad : Slice (Array U8 64#usize)) (rd : ultrahonk_core.proof.Reader)
    (pf : Slice U8) (zk : Bool) (slot : ultrahonk_core.field.Plain) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + z zk) ≤ pf.length) :
    ultrahonk_core.proof.Reader.plain_into rd pf zk slot ⦃ res rd' slot' =>
      match res with
      | .Ok () => firstErr bad pf.val (opt zk [.s]) o = none ∧
          rd'.pos.val = 32 * (o + z zk) ∧
          (zk = true → Valid slot' ∧ value slot' = numAt pf.val o)
      | .Err e => firstErr bad pf.val (opt zk [.s]) o = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.plain_into
  cases zk
  · simp [opt, fe_nil, hp, Tx.zb]
  · simp only [ite_true]
    step with plain_spec rd pf o hp (by simpa [Tx.zb] using hl) as ⟨res, rd1, hp1, hres⟩
    rcases res with q | e
    · obtain ⟨hq, hg, hv⟩ := hres
      simp [core.result.Result.Insts.CoreOpsTry.branch, opt, fe_s, hq, hp1, hg, hv, Tx.zb]
    · obtain ⟨he, hg⟩ := hres
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, opt, fe_s, hg, he]

/-- `round` reads `count` scalars, held as decoded, from word `o` into the first entries of
`row`. -/
theorem round_spec (rd : ultrahonk_core.proof.Reader) (pf : Slice U8)
    (row : Array ultrahonk_core.field.Plain 9#usize) (count : Usize) (o : ℕ)
    (hc : count.val ≤ 9) (hp : rd.pos.val = 32 * o) (hl : 32 * (o + count.val) ≤ pf.length) :
    ultrahonk_core.proof.Reader.round rd pf row count ⦃ res rd' row' =>
      match res with
      | .Ok () => Canon pf.val o count.val ∧ rd'.pos.val = 32 * (o + count.val) ∧
          (∀ k < count.val, Valid (row'.val[k]!) ∧ value (row'.val[k]!) = numAt pf.val (o + k)) ∧
          (∀ k, count.val ≤ k → row'.val[k]! = row.val[k]!)
      | .Err e => e = .NonCanonicalField ∧ ¬ Canon pf.val o count.val ⦄ := by
  unfold ultrahonk_core.proof.Reader.round ultrahonk_core.proof.Reader.round_loop
  apply loop.spec_decr_nat
    (measure := fun (st : ultrahonk_core.proof.Reader × Array ultrahonk_core.field.Plain 9#usize
      × Usize) => count.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ count.val ∧ st.1.pos.val = 32 * (o + st.2.2.val) ∧
      Canon pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, Valid (st.2.1.val[k]!) ∧ value (st.2.1.val[k]!) = numAt pf.val (o + k)) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = row.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hcan, hv, hrest⟩
    unfold ultrahonk_core.proof.Reader.round_loop.body
    dsimp only at hi hp1 hcan hv hrest ⊢
    split
    · step with plain_spec rd1 pf (o + i.val) (by rw [hp1]) (by scalar_tac) as
        ⟨res, rd2, hp2, hres⟩
      split
      · rename_i f
        obtain ⟨hlt, hf, hfv⟩ := hres
        step as ⟨out2, hout2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hcan k hki
          · rw [show k = i.val by omega]; exact hlt
        · intro k hk
          rw [hout2]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact ⟨hf, hfv⟩
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hout2, get_set_ne _ _ _ _ (by omega)]
          exact hrest k (by omega)
      · obtain ⟨he, hn⟩ := hres
        simp only [spec_ok]
        exact ⟨he, fun hc' => hn (hc' i.val (by scalar_tac))⟩
    · have : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hcan hv hrest
      exact ⟨hcan, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun k _ => rfl⟩

/-- Entry `k` of round `i` of `a`. -/
abbrev rc {α : Type} [Inhabited α] (a : Array (Array α 9#usize) 25#usize) (i k : ℕ) : α :=
  (a.val[i]!).val[k]!

/-- `rounds` reads `log_n` rounds of `count` scalars, held as decoded, from word `o`. -/
theorem rounds_spec (rd : ultrahonk_core.proof.Reader) (pf : Slice U8)
    (out : Array (Array ultrahonk_core.field.Plain 9#usize) 25#usize) (n count : Usize) (o : ℕ)
    (hn : n.val ≤ 25) (hc : count.val ≤ 9) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + n.val * count.val) ≤ pf.length) :
    ultrahonk_core.proof.Reader.rounds rd pf out n count ⦃ res rd' out' =>
      match res with
      | .Ok () => Canon pf.val o (n.val * count.val) ∧
          rd'.pos.val = 32 * (o + n.val * count.val) ∧
          (∀ i < n.val, ∀ k < count.val, Valid (rc out' i k) ∧
            value (rc out' i k) = numAt pf.val (o + i * count.val + k)) ∧
          (∀ i k, n.val ≤ i ∨ count.val ≤ k → rc out' i k = rc out i k)
      | .Err e => e = .NonCanonicalField ∧ ¬ Canon pf.val o (n.val * count.val) ⦄ := by
  unfold ultrahonk_core.proof.Reader.rounds ultrahonk_core.proof.Reader.rounds_loop
  apply loop.spec_decr_nat
    (measure := fun (st : ultrahonk_core.proof.Reader ×
      Array (Array ultrahonk_core.field.Plain 9#usize) 25#usize × Usize) => n.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ n.val ∧ st.1.pos.val = 32 * (o + st.2.2.val * count.val) ∧
      Canon pf.val o (st.2.2.val * count.val) ∧
      (∀ i < st.2.2.val, ∀ k < count.val, Valid (rc st.2.1 i k) ∧
        value (rc st.2.1 i k) = numAt pf.val (o + i * count.val + k)) ∧
      (∀ i k, st.2.2.val ≤ i ∨ count.val ≤ k → rc st.2.1 i k = rc out i k))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hcan, hv, hrest⟩
    unfold ultrahonk_core.proof.Reader.rounds_loop.body
    dsimp only at hi hp1 hcan hv hrest ⊢
    split
    · have hi25 : i.val < 25 := by scalar_tac
      step as ⟨row, back, hrow, hback⟩
      have hmul : i.val * count.val + count.val ≤ n.val * count.val := by
        have := Nat.mul_le_mul_right count.val (show i.val + 1 ≤ n.val by scalar_tac)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      step with round_spec rd1 pf row count (o + i.val * count.val) hc (by rw [hp1])
        (by omega) as ⟨res, rd2, row2, hres⟩
      split
      · obtain ⟨hcr, hp2, hvr, hrr⟩ := hres
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2, hi1, Nat.add_mul, Nat.one_mul]; ring, ?_, ?_, ?_,
          by scalar_tac⟩
        · rw [hi1, Nat.add_mul, Nat.one_mul, Canon_add]; exact ⟨hcan, hcr⟩
        · intro j hj k hk
          simp only [rc]
          rw [hback]
          by_cases hji : j = i.val
          · subst hji
            rw [get_set_eq _ _ _ (by scalar_tac)]
            exact hvr k hk
          · rw [get_set_ne _ _ _ _ hji]; exact hv j (by scalar_tac) k hk
        · intro j k hjk
          simp only [rc]
          rw [hback]
          by_cases hji : j = i.val
          · subst hji
            rw [get_set_eq _ _ _ (by scalar_tac)]
            rcases hjk with h1 | h1
            · scalar_tac
            · rw [hrr k h1, hrow]
              have := hrest i.val k (Or.inr h1)
              simp only [rc] at this
              rw [← this, getElem!_pos out1.val i.val (by scalar_tac)]
          · rw [get_set_ne _ _ _ _ hji]
            exact hrest j k (by scalar_tac)
      · obtain ⟨he, hn'⟩ := hres
        simp only [spec_ok]
        refine ⟨he, fun hc' => hn' ?_⟩
        have := (Canon_add (pf := pf.val) o (i.val * count.val) count.val).mp
          (fun k hk => hc' k (by omega))
        exact this.2
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hcan hv hrest
      exact ⟨hcan, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], by simp [Canon], fun i hi => by simp at hi,
      fun i k _ => rfl⟩

end Parser
