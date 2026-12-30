import FieldProof.ParserRefPair
/-! Specs of the stages of the reference `load_proof` in `src/reference_proof.rs` with `HostLog`,
against the same model as the core's in `ParserCoreLoad`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq RV)
open Claims (U4)

abbrev RP := reference_transcript.Proof
abbrev RZ := reference_transcript.ZkProof

/-- Point `k` of `a`, as bytes. -/
abbrev rk {N : Usize} (a : Array (Array U8 64#usize) N) (k : ℕ) : List U8 := (a.val[k]!).val

/-- A value and a bound give the canonical value of the cast. -/
theorem rv_of (x : U4) (m : ℕ) (h1 : u256 x = m) (h2 : m < r) : RV x (m : Sumcheck.F) :=
  ⟨by rw [h1]; exact h2, by rw [h1]⟩

/-- The fields the reference witness stage fills, read from word `o`. -/
def RW (zk : Bool) (pf : List U8) (o : ℕ) (out : RP) (ex : RZ) : Prop :=
  out.w1.val = seg pf (o + 2 * z zk) 2 ∧ out.w2.val = seg pf (o + 2 * z zk + 2) 2 ∧
  out.w3.val = seg pf (o + 2 * z zk + 4) 2 ∧
  out.lookup_read_counts.val = seg pf (o + 2 * z zk + 6) 2 ∧
  out.lookup_read_tags.val = seg pf (o + 2 * z zk + 8) 2 ∧
  out.w4.val = seg pf (o + 2 * z zk + 10) 2 ∧
  out.lookup_inverses.val = seg pf (o + 2 * z zk + 12) 2 ∧
  out.z_perm.val = seg pf (o + 2 * z zk + 14) 2 ∧
  (zk = true → ex.gemini_masking_poly.val = seg pf o 2 ∧
    rk ex.libra_commitments 0 = seg pf (o + 18) 2 ∧
    RV ex.libra_sum (numAt pf (o + 20) : Sumcheck.F))

/-- The reference witness stage reads `LW` from word `o`. -/
theorem read_witnesses_spec (h : host_log.HostLog) (rd : reference_transcript.Reader)
    (zk : Bool) (pf : Slice U8) (out : RP) (extra : RZ) (o : ℕ) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 16 + 5 * z zk) ≤ pf.length) :
    reference_proof.read_witnesses HR rd pf h zk out extra ⦃ res rd' out' ex' =>
      match res with
      | .Ok () => firstErr h.bad pf.val (LW zk) o = none ∧
          rd'.pos.val = 32 * (o + 16 + 5 * z zk) ∧
          out' = { out with
            w1 := out'.w1, w2 := out'.w2, w3 := out'.w3, w4 := out'.w4,
            lookup_read_counts := out'.lookup_read_counts,
            lookup_read_tags := out'.lookup_read_tags,
            lookup_inverses := out'.lookup_inverses, z_perm := out'.z_perm } ∧
          RW zk pf.val o out' ex'
      | .Err e => ∃ q, e = ofPE q ∧ firstErr h.bad pf.val (LW zk) o = some q ⦄ := by
  unfold reference_proof.read_witnesses
  have hz := z_le zk
  simp only [LW]
  step with ref_g1_if_spec h rd pf zk o hp (by omega) as ⟨r0, rd1, h0⟩
  rcases r0 with q0 | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h0; ⟨q, hq, fe_some _ hf⟩
  obtain ⟨f0, p1, q0v⟩ := h0
  bok
  rw [fe_none _ f0 (o' := o + 2 * z zk) (by rw [W_opt_p])]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  step with ref_g1_spec h rd1 pf (o + 2 * z zk) p1 (by omega) as ⟨r1, rd2, p2, h1⟩
  rcases r1 with v1 | e
  swap
  · berr; exact ⟨.InvalidPoint, h1.1, fe_cons_err _ h1.2⟩
  obtain ⟨hv1, hg1⟩ := h1
  bok
  rw [fe_cons_ok (i := .p) _ hg1, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd2 pf (o + 2 * z zk + 2) p2 (by omega) as ⟨r2, rd3, p3, h2⟩
  rcases r2 with v2 | e
  swap
  · berr; exact ⟨.InvalidPoint, h2.1, fe_cons_err _ h2.2⟩
  obtain ⟨hv2, hg2⟩ := h2
  bok
  rw [fe_cons_ok (i := .p) _ hg2, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd3 pf (o + 2 * z zk + 2 + 2) p3 (by omega) as ⟨r3, rd4, p4, h3⟩
  rcases r3 with v3 | e
  swap
  · berr; exact ⟨.InvalidPoint, h3.1, fe_cons_err _ h3.2⟩
  obtain ⟨hv3, hg3⟩ := h3
  bok
  rw [fe_cons_ok (i := .p) _ hg3, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd4 pf (o + 2 * z zk + 2 + 2 + 2) p4 (by omega) as ⟨r4, rd5, p5, h4⟩
  rcases r4 with v4 | e
  swap
  · berr; exact ⟨.InvalidPoint, h4.1, fe_cons_err _ h4.2⟩
  obtain ⟨hv4, hg4⟩ := h4
  bok
  rw [fe_cons_ok (i := .p) _ hg4, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd5 pf (o + 2 * z zk + 2 + 2 + 2 + 2) p5 (by omega) as
    ⟨r5, rd6, p6, h5⟩
  rcases r5 with v5 | e
  swap
  · berr; exact ⟨.InvalidPoint, h5.1, fe_cons_err _ h5.2⟩
  obtain ⟨hv5, hg5⟩ := h5
  bok
  rw [fe_cons_ok (i := .p) _ hg5, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd6 pf (o + 2 * z zk + 2 + 2 + 2 + 2 + 2) p6 (by omega) as
    ⟨r6, rd7, p7, h6⟩
  rcases r6 with v6 | e
  swap
  · berr; exact ⟨.InvalidPoint, h6.1, fe_cons_err _ h6.2⟩
  obtain ⟨hv6, hg6⟩ := h6
  bok
  rw [fe_cons_ok (i := .p) _ hg6, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd7 pf (o + 2 * z zk + 2 + 2 + 2 + 2 + 2 + 2) p7 (by omega) as
    ⟨r7, rd8, p8, h7⟩
  rcases r7 with v7 | e
  swap
  · berr; exact ⟨.InvalidPoint, h7.1, fe_cons_err _ h7.2⟩
  obtain ⟨hv7, hg7⟩ := h7
  bok
  rw [fe_cons_ok (i := .p) _ hg7, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd8 pf (o + 2 * z zk + 2 + 2 + 2 + 2 + 2 + 2 + 2) p8 (by omega) as
    ⟨r8, rd9, p9, h8⟩
  rcases r8 with v8 | e
  swap
  · berr; exact ⟨.InvalidPoint, h8.1, fe_cons_err _ h8.2⟩
  obtain ⟨hv8, hg8⟩ := h8
  bok
  rw [fe_cons_ok (i := .p) _ hg8, show It.w .p = 2 from rfl]
  step with ref_g1_if_spec h rd9 pf zk (o + 2 * z zk + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2) p9
    (by omega) as ⟨r9, rd10, h9⟩
  rcases r9 with q9 | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h9; ⟨q, hq, fe_some _ hf⟩
  obtain ⟨f9, p10, q9v⟩ := h9
  bok
  rw [fe_none _ f9 (o' := o + 2 * z zk + 16 + 2 * z zk) (by rw [W_opt_p])]
  step as ⟨t1, back, ht1, hback⟩
  step with ref_fr_if_spec h.bad rd10 pf zk (o + 2 * z zk + 16 + 2 * z zk) (by rw [p10])
    (by omega) as ⟨r10, rd11, h10⟩
  rcases r10 with x | e
  · obtain ⟨f10, p11, xv⟩ := h10
    berr
    refine ⟨f10, by rw [p11]; omega, trivial, ?_⟩
    refine ⟨hv1, by rw [hv2], by rw [hv3], by rw [hv4], by rw [hv5], by rw [hv6], by rw [hv7],
      by rw [hv8], fun hzk => ?_⟩
    subst hzk
    simp only [Tx.zb, ite_true] at xv q9v q0v ⊢
    obtain ⟨xa, xb⟩ := xv (by simp)
    refine ⟨q0v (by simp), ?_, rv_of _ _ (by rw [xa]) (by rw [← xa] at xb ⊢; simpa using xb)⟩
    rw [hback]; simp [rk, q9v]
  · berr; exact h10

theorem rnoe : reference_transcript.NUMBER_OF_ENTITIES = 41#usize := by
  unfold reference_transcript.NUMBER_OF_ENTITIES; rfl

/-- The fields the reference sumcheck stage fills, read from word `o`. -/
def RS (zk : Bool) (n : ℕ) (pf : List U8) (o : ℕ) (out0 out : RP) (ex : RZ) : Prop :=
  (∀ i < n, ∀ k < cnt zk, RV (rc out.sumcheck_univariates i k)
    (numAt pf (o + i * cnt zk + k) : Sumcheck.F)) ∧
  (∀ i k, n ≤ i ∨ cnt zk ≤ k →
    rc out.sumcheck_univariates i k = rc out0.sumcheck_univariates i k) ∧
  (∀ k < 41, RV (out.sumcheck_evaluations.val[k]!)
    (numAt pf (o + n * cnt zk + z zk + k) : Sumcheck.F)) ∧
  (zk = true → RV ex.gemini_masking_eval (numAt pf (o + n * cnt zk) : Sumcheck.F) ∧
    RV ex.libra_evaluation (numAt pf (o + n * cnt zk + 42) : Sumcheck.F) ∧
    rk ex.libra_commitments 1 = seg pf (o + n * cnt zk + 43) 2 ∧
    rk ex.libra_commitments 2 = seg pf (o + n * cnt zk + 45) 2)

/-- The reference sumcheck stage reads `LS` from word `o`. -/
theorem read_sumcheck_spec (h : host_log.HostLog) (rd : reference_transcript.Reader)
    (zk : Bool) (n : Usize) (pf : Slice U8) (out : RP) (extra : RZ) (o : ℕ) (hn : n.val ≤ 25)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + n.val * cnt zk + 41 + 6 * z zk) ≤ pf.length) :
    reference_proof.read_sumcheck HR rd pf h zk n out extra ⦃ res rd' out' ex' =>
      match res with
      | .Ok () => firstErr h.bad pf.val (LS zk n.val) o = none ∧
          rd'.pos.val = 32 * (o + n.val * cnt zk + 41 + 6 * z zk) ∧
          out' = { out with
            sumcheck_univariates := out'.sumcheck_univariates,
            sumcheck_evaluations := out'.sumcheck_evaluations } ∧
          ex' = { extra with
            gemini_masking_eval := ex'.gemini_masking_eval,
            libra_commitments := ex'.libra_commitments,
            libra_evaluation := ex'.libra_evaluation } ∧
          rk ex'.libra_commitments 0 = rk extra.libra_commitments 0 ∧
          RS zk n.val pf.val o out out' ex'
      | .Err e => ∃ q, e = ofPE q ∧ firstErr h.bad pf.val (LS zk n.val) o = some q ⦄ := by
  unfold reference_proof.read_sumcheck
  have hz := z_le zk
  have hc9 : cnt zk ≤ 9 := by unfold cnt; omega
  have hpl : pf.length = pf.val.length := rfl
  simp only [LS]
  step with read_rounds_spec rd pf out.sumcheck_univariates n zk o hn hp (by omega) as
    ⟨r0, rd1, a0, h0⟩
  rcases r0 with _ | e
  swap
  · berr; exact ⟨.NonCanonicalField, h0.1, rep_s_some _ h0.2⟩
  obtain ⟨f0, p1, v0, fr0⟩ := h0
  bok
  rw [fe_none _ (rep_s_none f0) (o' := o + n.val * cnt zk) (by rw [W_rep_s])]
  step with ref_fr_if_spec h.bad rd1 pf zk (o + n.val * cnt zk) p1 (by omega) as
    ⟨r1, rd2, h1⟩
  rcases r1 with x1 | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h1; ⟨q, hq, fe_some _ hf⟩
  obtain ⟨g1, p2, x1v⟩ := h1
  bok
  rw [fe_none _ g1 (o' := o + n.val * cnt zk + z zk) (by rw [W_opt_s])]
  rw [rnoe]
  step with read_frs_spec rd2 pf out.sumcheck_evaluations 41#usize (o + n.val * cnt zk + z zk)
    (by simp) p2 (by simp; omega) as ⟨r2, rd3, a1, h2⟩
  rcases r2 with _ | e
  swap
  · berr; exact ⟨.NonCanonicalField, h2.1, rep_s_some _ (by simpa using h2.2)⟩
  obtain ⟨g2, p3, v2, -⟩ := h2
  bok
  rw [fe_none _ (rep_s_none (by simpa using g2)) (o' := o + n.val * cnt zk + z zk + 41)
    (by rw [W_rep_s])]
  step with ref_fr_if_spec h.bad rd3 pf zk (o + n.val * cnt zk + z zk + 41) (by rw [p3])
    (by omega) as ⟨r3, rd4, h3⟩
  rcases r3 with x3 | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h3; ⟨q, hq, fe_some _ hf⟩
  obtain ⟨g3, p4, x3v⟩ := h3
  bok
  rw [fe_none _ g3 (o' := o + n.val * cnt zk + z zk + 41 + z zk) (by rw [W_opt_s])]
  step with ref_g1_if_spec h rd4 pf zk (o + n.val * cnt zk + z zk + 41 + z zk) p4
    (by omega) as ⟨r4, rd5, h4⟩
  rcases r4 with q4 | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h4; ⟨q, hq, fe_some _ hf⟩
  obtain ⟨g4, p5, q4v⟩ := h4
  bok
  rw [fe_none _ g4 (o' := o + n.val * cnt zk + z zk + 41 + z zk + 2 * z zk) (by rw [W_opt_p])]
  step as ⟨t2, back1, ht2, hback1⟩
  step with ref_g1_if_spec h rd5 pf zk (o + n.val * cnt zk + z zk + 41 + z zk + 2 * z zk) p5
    (by omega) as ⟨r5, rd6, h5⟩
  rcases r5 with q5 | e
  · obtain ⟨g5, p6, q5v⟩ := h5
    bok
    step as ⟨a3, ha3⟩
    refine ⟨g5, by rw [p6]; omega, by rw [ha3, hback1]; simp [rk], ?_⟩
    have hcan : ∀ i < n.val, ∀ k < cnt zk, numAt pf.val (o + i * cnt zk + k) < r := by
      intro i hi k hk
      have hm : i * cnt zk + k < n.val * cnt zk := by
        have := Nat.mul_le_mul_right (cnt zk) (show i + 1 ≤ n.val by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have := f0 (i * cnt zk + k) hm
      rwa [← Nat.add_assoc] at this
    refine ⟨fun i hi k hk => rv_of _ _ (v0 i hi k hk) (hcan i hi k hk), fr0,
      fun k hk => rv_of _ _ (v2 k (by simpa using hk)) (by simpa using g2 k (by simpa using hk)),
      fun hzk => ?_⟩
    subst hzk
    simp only [Tx.zb, ite_true] at x1v x3v q4v q5v
    obtain ⟨x1a, x1b⟩ := x1v (by simp)
    obtain ⟨x3a, x3b⟩ := x3v (by simp)
    refine ⟨rv_of _ _ x1a x1b, ?_, ?_, ?_⟩
    · have e42 : o + n.val * cnt true + 1 + 41 = o + n.val * cnt true + 42 := by omega
      rw [e42] at x3a x3b
      exact rv_of _ _ x3a x3b
    · rw [ha3, hback1]; simp [rk, q4v]
    · rw [ha3]; simp [rk, q5v]
  · berr; exact h5

/-- The fields the reference opening stage fills, read from word `o`. -/
def RO (zk : Bool) (n : ℕ) (pf : List U8) (o : ℕ) (out0 out : RP) (ex : RZ) : Prop :=
  (∀ k < n - 1, rk out.gemini_fold_comms k = seg pf (o + 2 * k) 2) ∧
  (∀ k, n - 1 ≤ k → out.gemini_fold_comms.val[k]! = out0.gemini_fold_comms.val[k]!) ∧
  (∀ k < n, RV (out.gemini_a_evaluations.val[k]!) (numAt pf (o + 2 * (n - 1) + k) : Sumcheck.F)) ∧
  (∀ k, n ≤ k → out.gemini_a_evaluations.val[k]! = out0.gemini_a_evaluations.val[k]!) ∧
  (zk = true → ∀ k < 4,
    RV (ex.libra_poly_evals.val[k]!) (numAt pf (o + 2 * (n - 1) + n + k) : Sumcheck.F)) ∧
  out.shplonk_q.val = seg pf (o + 2 * (n - 1) + n + 4 * z zk) 2 ∧
  out.kzg_quotient.val = seg pf (o + 2 * (n - 1) + n + 4 * z zk + 2) 2

theorem ref_libra_count_spec (zk : Bool) :
    (if zk then ok reference_transcript.LIBRA_EVALUATIONS else ok 0#usize) ⦃ c =>
      c.val = 4 * z zk ⦄ := by
  unfold reference_transcript.LIBRA_EVALUATIONS
  cases zk <;> simp [Tx.zb]

/-- The reference opening stage reads `LO` from word `o`. -/
theorem read_opening_spec (h : host_log.HostLog) (rd : reference_transcript.Reader) (zk : Bool)
    (n : Usize) (pf : Slice U8) (out : RP) (extra : RZ) (o : ℕ) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 25) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 2 * (n.val - 1) + n.val + 4 * z zk + 4) ≤ pf.length) :
    reference_proof.read_opening HR rd pf h zk n out extra ⦃ res _rd' out' ex' =>
      match res with
      | .Ok () => firstErr h.bad pf.val (LO zk n.val) o = none ∧
          out' = { out with
            gemini_fold_comms := out'.gemini_fold_comms,
            gemini_a_evaluations := out'.gemini_a_evaluations,
            shplonk_q := out'.shplonk_q, kzg_quotient := out'.kzg_quotient } ∧
          ex' = { extra with libra_poly_evals := ex'.libra_poly_evals } ∧
          RO zk n.val pf.val o out out' ex'
      | .Err e => ∃ q, e = ofPE q ∧ firstErr h.bad pf.val (LO zk n.val) o = some q ⦄ := by
  unfold reference_proof.read_opening
  have hz := z_le zk
  have hpl : pf.length = pf.val.length := rfl
  simp only [LO]
  step as ⟨m, hm⟩
  step with read_points_spec h rd pf out.gemini_fold_comms m o (by simp; omega) hp (by omega) as
    ⟨r0, rd1, a0, h0⟩
  rcases r0 with _ | e
  swap
  · berr; exact ⟨.InvalidPoint, h0.1, hm ▸ rep_p_some _ h0.2⟩
  obtain ⟨f0, p1, v0, fr0⟩ := h0
  rw [hm] at f0 p1 v0 fr0
  bok
  rw [fe_none _ (rep_p_none f0) (o' := o + 2 * (n.val - 1)) (by rw [W_rep_p])]
  step with read_frs_spec rd1 pf out.gemini_a_evaluations n (o + 2 * (n.val - 1))
    (by simp; omega) p1 (by omega) as ⟨r1, rd2, a1, h1⟩
  rcases r1 with _ | e
  swap
  · berr; exact ⟨.NonCanonicalField, h1.1, rep_s_some _ h1.2⟩
  obtain ⟨f1, p2, v1, fr1⟩ := h1
  bok
  rw [fe_none _ (rep_s_none f1) (o' := o + 2 * (n.val - 1) + n.val) (by rw [W_rep_s])]
  step with ref_libra_count_spec zk as ⟨c, hc⟩
  step with read_frs_spec rd2 pf extra.libra_poly_evals c (o + 2 * (n.val - 1) + n.val)
    (by simp; omega) p2 (by omega) as ⟨r2, rd3, a2, h2⟩
  rcases r2 with _ | e
  swap
  · berr; exact ⟨.NonCanonicalField, h2.1, hc ▸ rep_s_some _ h2.2⟩
  obtain ⟨f2, p3, v2, -⟩ := h2
  rw [hc] at f2 p3 v2
  bok
  rw [fe_none _ (rep_s_none f2) (o' := o + 2 * (n.val - 1) + n.val + 4 * z zk) (by rw [W_rep_s])]
  step with ref_g1_spec h rd3 pf (o + 2 * (n.val - 1) + n.val + 4 * z zk) p3 (by omega) as
    ⟨r3, rd4, p4, h3⟩
  rcases r3 with v3 | e
  swap
  · berr; exact ⟨.InvalidPoint, h3.1, fe_cons_err _ h3.2⟩
  obtain ⟨hv3, hg3⟩ := h3
  bok
  rw [fe_cons_ok (i := .p) _ hg3, show It.w .p = 2 from rfl]
  step with ref_g1_spec h rd4 pf (o + 2 * (n.val - 1) + n.val + 4 * z zk + 2) p4 (by omega) as
    ⟨r4, rd5, p5, h4⟩
  rcases r4 with v4 | e
  swap
  · berr; exact ⟨.InvalidPoint, h4.1, fe_cons_err _ h4.2⟩
  obtain ⟨hv4, hg4⟩ := h4
  berr
  have hcan1 : ∀ k < n.val, numAt pf.val (o + 2 * (n.val - 1) + k) < r := f1
  refine ⟨by rw [fe_cons_ok (i := .p) _ hg4]; rfl, trivial, trivial, v0, fr0,
    fun k hk => rv_of _ _ (v1 k hk) (hcan1 k hk), fr1, fun hzk k hk => ?_, hv3, hv4⟩
  subst hzk
  have hk' : k < 4 * z true := by simp [Tx.zb]; omega
  exact rv_of _ _ (v2 k hk') (f2 k hk')

theorem sat_sub_one_spec (n : Usize) :
    lift (core.num.Usize.saturating_sub n 1#usize) ⦃ v => v.val = n.val - 1 ⦄ := by
  simp only [lift, spec_ok, core.num.Usize.saturating_sub, UScalar.saturating_sub]
  have h : n.val - 1 < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; omega
  have h1 : (1#usize).val = 1 := rfl
  show (BitVec.ofNat _ (max 0 (n.val - (1#usize).val))).toNat = _
  rw [h1, BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _)]
  exact Nat.mod_eq_of_lt h

theorem ref_proof_fields_spec (zk : Bool) (n : Usize) (h1 : 1 ≤ n.val) (h25 : n.val ≤ 25) :
    reference_transcript.proof_fields zk n ⦃ v => v.val = Tot zk n.val ⦄ := by
  unfold reference_transcript.proof_fields reference_transcript.number_of_entities
    reference_transcript.batched_relation_partial_length
  simp only [reference_transcript.NUMBER_OF_WITNESS_ENTITIES,
    reference_transcript.PAIRING_POINTS_SIZE, reference_transcript.ZK_BATCHED_RELATION_PARTIAL_LENGTH,
    reference_transcript.BATCHED_RELATION_PARTIAL_LENGTH, reference_transcript.NUMBER_OF_ENTITIES,
    reference_transcript.NUMBER_OF_ENTITIES_ZK, reference_transcript.LIBRA_COMMITMENTS,
    reference_transcript.LIBRA_EVALUATIONS]
  cases zk
  · simp only [Bool.false_eq_true, ite_false, bind_ok]
    step with sat_sub_one_spec n as ⟨fc, hfc⟩
    step*
    simp_all [Tot, cnt, Tx.zb]; omega
  · simp only [ite_true, bind_ok]
    step with sat_sub_one_spec n as ⟨fc, hfc⟩
    step*
    simp_all [Tot, cnt, Tx.zb]; omega

/-- Entry `k` of a repeated array. -/
theorem rep_get {α : Type} [Inhabited α] {N : Usize} (v : α) (k : ℕ) (hk : k < N.val) :
    (Array.repeat N v).val[k]! = v := by
  unfold Array.repeat
  rw [getElem!_pos _ _ (by simp; omega)]
  simp

/-- A parsed reference proof holds the model's values. -/
def RefOut (zk : Bool) (n : ℕ) (pf : List U8) (L : L8) (p : RP) : Prop :=
  ∃ ex : RZ, p.zk = (if zk then some ex else none) ∧
  (∀ k < 8, RV (p.pairing_point_object.val[k]!)
    (Consistency.Core.beNum (lim L k) : Sumcheck.F)) ∧
  RW zk pf 8 p ex ∧
  (∀ i < 25, ∀ k < 9, RV (rc p.sumcheck_univariates i k) (mR zk n pf i k : Sumcheck.F)) ∧
  (∀ k < 41, RV (p.sumcheck_evaluations.val[k]!)
    (numAt pf (oS zk + n * cnt zk + z zk + k) : Sumcheck.F)) ∧
  (zk = true → RV ex.gemini_masking_eval (numAt pf (oS zk + n * cnt zk) : Sumcheck.F) ∧
    RV ex.libra_evaluation (numAt pf (oS zk + n * cnt zk + 42) : Sumcheck.F) ∧
    rk ex.libra_commitments 1 = seg pf (oS zk + n * cnt zk + 43) 2 ∧
    rk ex.libra_commitments 2 = seg pf (oS zk + n * cnt zk + 45) 2) ∧
  (∀ k < 24, rk p.gemini_fold_comms k = mF zk n pf k) ∧
  (∀ k < 25, RV (p.gemini_a_evaluations.val[k]!) (mA zk n pf k : Sumcheck.F)) ∧
  (zk = true → ∀ k < 4, RV (ex.libra_poly_evals.val[k]!)
    (numAt pf (oO zk n + 2 * (n - 1) + n + k) : Sumcheck.F)) ∧
  p.shplonk_q.val = seg pf (oO zk n + 2 * (n - 1) + n + 4 * z zk) 2 ∧
  p.kzg_quotient.val = seg pf (oO zk n + 2 * (n - 1) + n + 4 * z zk + 2) 2

theorem rv_zero (u : U4) (hu : u256 u = 0) : RV u ((0 : ℕ) : Sumcheck.F) :=
  rv_of u 0 hu (by unfold r; norm_num)

/-- The reference `load_proof` with `HostLog`. -/
theorem ref_load_proof_spec (h : host_log.HostLog) (zk : Bool) (n : Usize) (pf : Slice U8) :
    reference_proof.load_proof HR h zk n pf ⦃ res =>
      ∃ L : L8, (LenOk zk n.val pf.val.length → ∀ k < 8, (lim L k).val = seg pf.val k 1) ∧
      match res with
      | .Ok p => loadErr h.bad zk n.val pf.val L = none ∧ RefOut zk n.val pf.val L p
      | .Err e => ∃ q, e = ofPE q ∧ loadErr h.bad zk n.val pf.val L = some q ⦄ := by
  unfold reference_proof.load_proof
  have hpl : pf.length = pf.val.length := rfl
  have hz := z_le zk
  simp only [reference_transcript.CONST_PROOF_SIZE_LOG_N, reference_transcript.FIELD_ELEMENT_SIZE]
  split
  · rename_i h0
    have : n.val = 0 := by simp [h0]
    simp only [spec_ok]
    exact ⟨L0, fun hL => by unfold LenOk at hL; omega, ⟨.ProofLength, rfl, by simp [loadErr, LenOk, this]⟩⟩
  rename_i h0
  have hn1 : 1 ≤ n.val := by
    have : n.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    omega
  split
  · rename_i h25
    have : 25 < n.val := by scalar_tac
    simp only [spec_ok]
    have hL : ¬ LenOk zk n.val pf.val.length := fun hL => by unfold LenOk at hL; omega
    exact ⟨L0, fun hL' => absurd hL' hL, ⟨.ProofLength, rfl, by simp [loadErr, hL]⟩⟩
  rename_i h25
  have hn : n.val ≤ 25 := by scalar_tac
  step with ref_proof_fields_spec zk n hn1 hn as ⟨v, hv⟩
  have hTb : Tot zk n.val ≤ 400 := by unfold Tot cnt; have := Nat.mul_le_mul_right (8 + z zk) hn; omega
  step as ⟨i2, hi2⟩
  split
  · rename_i hne
    have : pf.val.length ≠ 32 * Tot zk n.val := by
      intro e
      have : pf.len = i2 := UScalar.eq_of_val_eq (by simp only [Slice.len_val]; rw [hi2, hv]; omega)
      simp [this] at hne
    simp only [spec_ok]
    exact ⟨L0, fun hL => by unfold LenOk at hL; omega, ⟨.ProofLength, rfl, by simp [loadErr, LenOk, this]⟩⟩
  rename_i heq
  have hlen : pf.val.length = 32 * Tot zk n.val := by
    have : pf.val.length = i2.val := by simpa using heq
    rw [this, hi2, hv]; ring
  have hLen : LenOk zk n.val pf.val.length := ⟨hn1, hn, hlen⟩
  have hT : Tot zk n.val = 8 + (16 + 5 * z zk) + (n.val * cnt zk + 41 + 6 * z zk) +
      (2 * (n.val - 1) + n.val + 4 * z zk + 4) := rfl
  step with Claims.zero_spec as ⟨u, hu⟩
  step with read_pairing_object_spec h { pos := 0#usize } pf rfl (by omega) as
    ⟨r0, rd1, hp1, L, hL, h0⟩
  have hLE : loadErr h.bad zk n.val pf.val L = match ppErr h.bad L with
      | some e => some e
      | none => firstErr h.bad pf.val (LW zk ++ (LS zk n.val ++ LO zk n.val)) 8 := by
    unfold loadErr; simp only [hLen, ↓reduceIte]; rfl
  rcases r0 with a | e
  swap
  · berr
    obtain ⟨q, hq, hf⟩ := h0
    exact ⟨L, fun _ => hL, q, hq, by rw [hLE, hf]⟩
  obtain ⟨hpp, hppo⟩ := h0
  rw [hpp] at hLE
  simp only at hLE
  bok
  step with read_witnesses_spec h rd1 zk pf _ _ 8 hp1 (by omega) as ⟨r1, rd2, out1, ex1, h1⟩
  rcases r1 with _ | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h1; ⟨L, fun _ => hL, q, hq, by rw [hLE]; exact fe_some _ hf⟩
  obtain ⟨f1, p2, fr1, cw⟩ := h1
  bok
  rw [fe_none _ f1 (o' := oS zk) (by rw [W_LW]; unfold oS; omega)] at hLE
  step with read_sumcheck_spec h rd2 zk n pf out1 ex1 (oS zk) hn (by rw [p2]; unfold oS; ring)
    (by unfold oS; omega) as ⟨r2, rd3, out2, ex2, h2⟩
  rcases r2 with _ | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h2; ⟨L, fun _ => hL, q, hq, by rw [hLE]; exact fe_some _ hf⟩
  obtain ⟨f2, p3, fr2, fx2, pk2, cs⟩ := h2
  bok
  rw [fe_none _ f2 (o' := oO zk n.val) (by rw [W_LS]; unfold oO; omega)] at hLE
  step with read_opening_spec h rd3 zk n pf out2 ex2 (oO zk n.val) hn1 hn
    (by rw [p3]; unfold oO; ring) (by unfold oO oS; omega) as ⟨r3, rd4, out3, ex3, h3⟩
  rcases r3 with _ | e
  swap
  · berr; exact let ⟨q, hq, hf⟩ := h3; ⟨L, fun _ => hL, q, hq, by rw [hLE]; exact hf⟩
  obtain ⟨f3, fr3, fx3, co⟩ := h3
  bok
  obtain ⟨cs1, cs2, cs3, cs4⟩ := cs
  obtain ⟨co1, co2, co3, co4, co5, co6, co7⟩ := co
  have su3 : out3.sumcheck_univariates = out2.sumcheck_univariates :=
    congrArg (·.sumcheck_univariates) fr3
  have se3 : out3.sumcheck_evaluations = out2.sumcheck_evaluations :=
    congrArg (·.sumcheck_evaluations) fr3
  have su1 := congrArg (·.sumcheck_univariates) fr1
  have gf2 : out2.gemini_fold_comms = out1.gemini_fold_comms := congrArg (·.gemini_fold_comms) fr2
  have gf1 := congrArg (·.gemini_fold_comms) fr1
  have ga2 : out2.gemini_a_evaluations = out1.gemini_a_evaluations :=
    congrArg (·.gemini_a_evaluations) fr2
  have ga1 := congrArg (·.gemini_a_evaluations) fr1
  have pp : out3.pairing_point_object = a :=
    (congrArg (·.pairing_point_object) fr3).trans ((congrArg (·.pairing_point_object) fr2).trans
      (congrArg (·.pairing_point_object) fr1))
  have lc3 : ex3.libra_commitments = ex2.libra_commitments := congrArg (·.libra_commitments) fx3
  simp only at su1 gf1 ga1
  have key : ∀ zo : Option RZ, zo = (if zk then some ex3 else none) →
      RefOut zk n.val pf.val L { out3 with zk := zo } := by
    intro zo hzo
    refine ⟨ex3, hzo, by simp only; rw [pp]; exact hppo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, co6, co7⟩
    · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := cw
      have e3 := fr3; have e2 := fr2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hzk => ?_⟩
      · rw [← c1]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c2]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c3]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c4]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c5]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c6]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c7]; simp only; rw [e3]; simp only; rw [e2]
      · rw [← c8]; simp only; rw [e3]; simp only; rw [e2]
      · obtain ⟨d1, d2, d3⟩ := c9 hzk
        refine ⟨by rw [← d1, fx3, fx2], by rw [← d2, lc3, pk2], ?_⟩
        rw [fx3, fx2]; exact d3
    · intro i hi k hk
      simp only
      rw [su3]
      by_cases hik : i < n.val ∧ k < cnt zk
      · have := cs1 i hik.1 k hik.2
        simp only [mR, hik, and_self, ↓reduceIte]
        exact this
      · rw [cs2 i k (by omega), su1]
        simp only [mR, hik, ↓reduceIte]
        rw [show rc _ i k = u from by simp only [rc]; rw [rep_get _ _ hi, rep_get _ _ hk]]
        exact rv_zero u hu
    · intro k hk; simp only; rw [se3]; exact cs3 k hk
    · intro hzk
      obtain ⟨d1, d2, d3, d4⟩ := cs4 hzk
      refine ⟨by rw [fx3]; exact d1, by rw [fx3]; exact d2, by rw [lc3]; exact d3,
        by rw [lc3]; exact d4⟩
    · intro k hk
      simp only [mF]
      split
      · exact co1 k (by assumption)
      · simp only [rk]; rw [co2 k (by omega), gf2, gf1, rep_get _ _ hk]
        simp [Z64, Array.repeat]
    · intro k hk
      simp only [mA]
      split
      · exact co3 k (by assumption)
      · rw [co4 k (by omega), ga2, ga1, rep_get _ _ hk]; exact rv_zero u hu
    · exact co5
  split
  · rename_i hzk
    simp only [spec_ok]
    exact ⟨L, fun _ => hL, by rw [hLE]; exact f3, key _ (by simp [hzk])⟩
  · rename_i hzk
    simp only [spec_ok]
    exact ⟨L, fun _ => hL, by rw [hLE]; exact f3, key _ (by simp [hzk])⟩

end Parser
