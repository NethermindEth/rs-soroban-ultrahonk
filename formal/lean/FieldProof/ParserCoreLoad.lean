import FieldProof.ParserPair
/-! Specs of the stages of `ultrahonk_core::proof::load_proof` with `HostLog`: each stage
returns the error of the model's first failing element, and on success the fields it fills
hold the model's values. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)
open Rel.Core (FV)

abbrev CP := ultrahonk_core.proof.Proof host_log.Bytes64
abbrev CZ := ultrahonk_core.proof.ZkProof host_log.Bytes64

/-- Point `k` of `a`, as bytes. -/
abbrev pk {N : Usize} (a : Array host_log.Bytes64 N) (k : ℕ) : List U8 := (a.val[k]!).val

/-- The fields the witness stage fills, read from word `o`. -/
def CW (zk : Bool) (pf : List U8) (o : ℕ) (out : CP) (ex : CZ) : Prop :=
  out.w1.val = seg pf (o + 2 * z zk) 2 ∧ out.w2.val = seg pf (o + 2 * z zk + 2) 2 ∧
  out.w3.val = seg pf (o + 2 * z zk + 4) 2 ∧
  out.lookup_read_counts.val = seg pf (o + 2 * z zk + 6) 2 ∧
  out.lookup_read_tags.val = seg pf (o + 2 * z zk + 8) 2 ∧
  out.w4.val = seg pf (o + 2 * z zk + 10) 2 ∧
  out.lookup_inverses.val = seg pf (o + 2 * z zk + 12) 2 ∧
  out.z_perm.val = seg pf (o + 2 * z zk + 14) 2 ∧
  (zk = true → ex.gemini_masking_poly.val = seg pf o 2 ∧
    pk ex.libra_commitments 0 = seg pf (o + 18) 2 ∧
    Valid ex.libra_sum ∧ value ex.libra_sum = numAt pf (o + 20))

theorem z_le (zk : Bool) : z zk ≤ 1 := by cases zk <;> simp [Tx.zb]

theorem W_opt_p (zk : Bool) : W (opt zk [.p]) = 2 * z zk := by
  rw [W_opt]; simp [W, It.w]; ring

theorem W_opt_s (zk : Bool) : W (opt zk [.s]) = z zk := by
  rw [W_opt]; simp [W, It.w]

/-- The witness stage reads `LW` from word `o`. -/
theorem witnesses_spec (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader) (zk : Bool)
    (pf : Slice U8) (out : CP) (extra : CZ) (o : ℕ) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 16 + 5 * z zk) ≤ pf.length) :
    ultrahonk_core.proof.Reader.witnesses HC rd h zk pf out extra ⦃ res rd' out' ex' =>
      match res with
      | .Ok () => firstErr h.bad pf.val (LW zk) o = none ∧
          rd'.pos.val = 32 * (o + 16 + 5 * z zk) ∧
          out' = { out with
            w1 := out'.w1, w2 := out'.w2, w3 := out'.w3, w4 := out'.w4,
            lookup_read_counts := out'.lookup_read_counts,
            lookup_read_tags := out'.lookup_read_tags,
            lookup_inverses := out'.lookup_inverses, z_perm := out'.z_perm } ∧
          ex'.libra_commitments.val.length = 3 ∧
          CW zk pf.val o out' ex'
      | .Err e => firstErr h.bad pf.val (LW zk) o = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.witnesses
  have hz := z_le zk
  simp only [LW]
  step with g1_into_spec h rd pf zk extra.gemini_masking_poly o hp (by omega) as
    ⟨r0, rd1, t0, h0⟩
  rcases r0 with _ | e
  swap
  · berr; exact fe_some _ h0
  obtain ⟨f0, p1, t0v⟩ := h0
  bok
  rw [fe_none _ f0 (o' := o + 2 * z zk) (by rw [W_opt_p])]
  simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append]
  step with g1_spec h rd1 pf (o + 2 * z zk) p1 (by omega) as ⟨r1, rd2, p2, h1⟩
  rcases r1 with v1 | e
  swap
  · berr; exact h1.1 ▸ fe_cons_err _ h1.2
  obtain ⟨hv1, hg1⟩ := h1
  bok
  rw [fe_cons_ok (i := .p) _ hg1, show It.w .p = 2 from rfl]
  step with g1_spec h rd2 pf (o + 2 * z zk + 2) p2 (by omega) as ⟨r2, rd3, p3, h2⟩
  rcases r2 with v2 | e
  swap
  · berr; exact h2.1 ▸ fe_cons_err _ h2.2
  obtain ⟨hv2, hg2⟩ := h2
  bok
  rw [fe_cons_ok (i := .p) _ hg2, show It.w .p = 2 from rfl]
  step with g1_spec h rd3 pf (o + 2 * z zk + 2 + 2) p3 (by omega) as ⟨r3, rd4, p4, h3⟩
  rcases r3 with v3 | e
  swap
  · berr; exact h3.1 ▸ fe_cons_err _ h3.2
  obtain ⟨hv3, hg3⟩ := h3
  bok
  rw [fe_cons_ok (i := .p) _ hg3, show It.w .p = 2 from rfl]
  step with g1_spec h rd4 pf (o + 2 * z zk + 2 + 2 + 2) p4 (by omega) as ⟨r4, rd5, p5, h4⟩
  rcases r4 with v4 | e
  swap
  · berr; exact h4.1 ▸ fe_cons_err _ h4.2
  obtain ⟨hv4, hg4⟩ := h4
  bok
  rw [fe_cons_ok (i := .p) _ hg4, show It.w .p = 2 from rfl]
  step with g1_spec h rd5 pf (o + 2 * z zk + 2 + 2 + 2 + 2) p5 (by omega) as ⟨r5, rd6, p6, h5⟩
  rcases r5 with v5 | e
  swap
  · berr; exact h5.1 ▸ fe_cons_err _ h5.2
  obtain ⟨hv5, hg5⟩ := h5
  bok
  rw [fe_cons_ok (i := .p) _ hg5, show It.w .p = 2 from rfl]
  step with g1_spec h rd6 pf (o + 2 * z zk + 2 + 2 + 2 + 2 + 2) p6 (by omega) as
    ⟨r6, rd7, p7, h6⟩
  rcases r6 with v6 | e
  swap
  · berr; exact h6.1 ▸ fe_cons_err _ h6.2
  obtain ⟨hv6, hg6⟩ := h6
  bok
  rw [fe_cons_ok (i := .p) _ hg6, show It.w .p = 2 from rfl]
  step with g1_spec h rd7 pf (o + 2 * z zk + 2 + 2 + 2 + 2 + 2 + 2) p7 (by omega) as
    ⟨r7, rd8, p8, h7⟩
  rcases r7 with v7 | e
  swap
  · berr; exact h7.1 ▸ fe_cons_err _ h7.2
  obtain ⟨hv7, hg7⟩ := h7
  bok
  rw [fe_cons_ok (i := .p) _ hg7, show It.w .p = 2 from rfl]
  step with g1_spec h rd8 pf (o + 2 * z zk + 2 + 2 + 2 + 2 + 2 + 2 + 2) p8 (by omega) as
    ⟨r8, rd9, p9, h8⟩
  rcases r8 with v8 | e
  swap
  · berr; exact h8.1 ▸ fe_cons_err _ h8.2
  obtain ⟨hv8, hg8⟩ := h8
  bok
  rw [fe_cons_ok (i := .p) _ hg8, show It.w .p = 2 from rfl]
  step as ⟨t1, back, ht1, hback⟩
  step with g1_into_spec h rd9 pf zk t1 (o + 2 * z zk + 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2)
    p9 (by omega) as ⟨r9, rd10, t2, h9⟩
  rcases r9 with _ | e
  swap
  · berr; exact fe_some _ h9
  obtain ⟨f9, p10, t2v⟩ := h9
  bok
  rw [fe_none _ f9 (o' := o + 2 * z zk + 16 + 2 * z zk) (by rw [W_opt_p])]
  step with plain_into_spec h.bad rd10 pf zk extra.libra_sum (o + 2 * z zk + 16 + 2 * z zk)
    (by rw [p10]) (by omega) as ⟨r10, rd11, q, h10⟩
  rcases r10 with _ | e
  · obtain ⟨f10, p11, qv⟩ := h10
    refine ⟨f10, by rw [p11]; omega, by rw [hback]; simp, ?_⟩
    refine ⟨hv1, by rw [hv2], by rw [hv3], by rw [hv4], by rw [hv5], by rw [hv6], by rw [hv7],
      by rw [hv8], fun hzk => ?_⟩
    subst hzk
    simp only [Tx.zb, ite_true] at qv t2v t0v ⊢
    refine ⟨t0v (by simp), ?_, (qv (by simp)).1, by rw [(qv (by simp)).2]⟩
    rw [hback]; simp [pk, t2v]
  · exact h10

theorem core_brpl_spec (zk : Bool) :
    ultrahonk_core.proof.batched_relation_partial_length zk ⦃ c => c.val = cnt zk ⦄ := by
  unfold ultrahonk_core.proof.batched_relation_partial_length
    ultrahonk_core.types.ZK_BATCHED_RELATION_PARTIAL_LENGTH
    ultrahonk_core.types.BATCHED_RELATION_PARTIAL_LENGTH
  cases zk <;> simp [cnt, Tx.zb]

theorem noe : ultrahonk_core.types.NUMBER_OF_ENTITIES = 41#usize := by
  unfold ultrahonk_core.types.NUMBER_OF_ENTITIES; rfl

theorem W_rep_s (n : ℕ) : W (List.replicate n .s) = n := by rw [W_rep]; simp [It.w]

theorem W_rep_p (n : ℕ) : W (List.replicate n .p) = 2 * n := by rw [W_rep]; simp [It.w]; ring

/-- The fields the sumcheck stage fills, read from word `o`. -/
def CS (zk : Bool) (n : ℕ) (pf : List U8) (o : ℕ) (out0 out : CP) (ex : CZ) : Prop :=
  (∀ i < n, ∀ k < cnt zk, Valid (rc out.sumcheck_univariates i k) ∧
    value (rc out.sumcheck_univariates i k) = numAt pf (o + i * cnt zk + k)) ∧
  (∀ i k, n ≤ i ∨ cnt zk ≤ k →
    rc out.sumcheck_univariates i k = rc out0.sumcheck_univariates i k) ∧
  (∀ k < 41, FV (out.sumcheck_evaluations.val[k]!)
    (numAt pf (o + n * cnt zk + z zk + k) : Sumcheck.F)) ∧
  (zk = true → FV ex.gemini_masking_eval (numAt pf (o + n * cnt zk) : Sumcheck.F) ∧
    FV ex.libra_evaluation (numAt pf (o + n * cnt zk + 42) : Sumcheck.F) ∧
    pk ex.libra_commitments 1 = seg pf (o + n * cnt zk + 43) 2 ∧
    pk ex.libra_commitments 2 = seg pf (o + n * cnt zk + 45) 2)

/-- The sumcheck stage reads `LS` from word `o`. -/
theorem sumcheck_spec (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader) (zk : Bool)
    (n : Usize) (pf : Slice U8) (out : CP) (extra : CZ) (o : ℕ) (hn : n.val ≤ 25)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + n.val * cnt zk + 41 + 6 * z zk) ≤ pf.length) :
    ultrahonk_core.proof.Reader.sumcheck HC rd h zk n pf out extra ⦃ res rd' out' ex' =>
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
          pk ex'.libra_commitments 0 = pk extra.libra_commitments 0 ∧
          CS zk n.val pf.val o out out' ex'
      | .Err e => firstErr h.bad pf.val (LS zk n.val) o = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.sumcheck
  have hz := z_le zk
  have hc9 : cnt zk ≤ 9 := by unfold cnt; omega
  have hpl : pf.length = pf.val.length := rfl
  simp only [LS]
  step with core_brpl_spec zk as ⟨c, hc⟩
  step with rounds_spec rd pf out.sumcheck_univariates n c o hn (by omega) hp
    (by rw [hc]; omega) as ⟨r0, rd1, a0, h0⟩
  rcases r0 with _ | e
  swap
  · berr; exact h0.1 ▸ (hc ▸ rep_s_some _ h0.2)
  obtain ⟨f0, p1, v0, fr0⟩ := h0
  rw [hc] at f0 p1 v0 fr0
  bok
  rw [fe_none _ (rep_s_none f0) (o' := o + n.val * cnt zk) (by rw [W_rep_s])]
  step with fr_into_spec h.bad rd1 pf zk extra.gemini_masking_eval (o + n.val * cnt zk) p1
    (by omega) as ⟨r1, rd2, f1, h1⟩
  rcases r1 with _ | e
  swap
  · berr; exact fe_some _ h1
  obtain ⟨g1, p2, f1v⟩ := h1
  bok
  rw [fe_none _ g1 (o' := o + n.val * cnt zk + z zk) (by rw [W_opt_s])]
  rw [noe]
  step with frs_spec rd2 pf out.sumcheck_evaluations 41#usize (o + n.val * cnt zk + z zk)
    (by simp) p2 (by simp; omega) as ⟨r2, rd3, a1, h2⟩
  rcases r2 with _ | e
  swap
  · berr; exact h2.1 ▸ rep_s_some _ (by simpa using h2.2)
  obtain ⟨g2, p3, v2, -⟩ := h2
  bok
  rw [fe_none _ (rep_s_none (by simpa using g2)) (o' := o + n.val * cnt zk + z zk + 41)
    (by rw [W_rep_s])]
  step with fr_into_spec h.bad rd3 pf zk extra.libra_evaluation (o + n.val * cnt zk + z zk + 41)
    (by rw [p3]) (by omega) as ⟨r3, rd4, f3, h3⟩
  rcases r3 with _ | e
  swap
  · berr; exact fe_some _ h3
  obtain ⟨g3, p4, f3v⟩ := h3
  bok
  rw [fe_none _ g3 (o' := o + n.val * cnt zk + z zk + 41 + z zk) (by rw [W_opt_s])]
  step as ⟨t, back, ht, hback⟩
  step with g1_into_spec h rd4 pf zk t (o + n.val * cnt zk + z zk + 41 + z zk) p4
    (by omega) as ⟨r4, rd5, t1, h4⟩
  rcases r4 with _ | e
  swap
  · berr; exact fe_some _ h4
  obtain ⟨g4, p5, t1v⟩ := h4
  bok
  rw [fe_none _ g4 (o' := o + n.val * cnt zk + z zk + 41 + z zk + 2 * z zk) (by rw [W_opt_p])]
  step as ⟨t2, back1, ht2, hback1⟩
  step with g1_into_spec h rd5 pf zk t2 (o + n.val * cnt zk + z zk + 41 + z zk + 2 * z zk) p5
    (by omega) as ⟨r5, rd6, t3, h5⟩
  rcases r5 with _ | e
  · obtain ⟨g5, p6, t3v⟩ := h5
    refine ⟨g5, by rw [p6]; omega, by rw [hback1, hback]; simp [pk], fun i hi k hk => v0 i hi k hk,
      fr0, fun k hk => by simpa using v2 k (by simpa using hk), fun hzk => ?_⟩
    subst hzk
    simp only [Tx.zb, ite_true] at f1v f3v t1v t3v
    refine ⟨f1v (by simp), by have := f3v (by simp); ring_nf at this ⊢; exact this, ?_, ?_⟩
    · rw [hback1, hback]; simp [pk, t1v]
    · rw [hback1]; simp [pk, t3v]
  · exact h5

/-- The fields the opening stage fills, read from word `o`. -/
def CO (zk : Bool) (n : ℕ) (pf : List U8) (o : ℕ) (out0 out : CP) (ex : CZ) : Prop :=
  (∀ k < n - 1, pk out.gemini_fold_comms k = seg pf (o + 2 * k) 2) ∧
  (∀ k, n - 1 ≤ k → out.gemini_fold_comms.val[k]! = out0.gemini_fold_comms.val[k]!) ∧
  (∀ k < n, FV (out.gemini_a_evaluations.val[k]!) (numAt pf (o + 2 * (n - 1) + k) : Sumcheck.F)) ∧
  (∀ k, n ≤ k → out.gemini_a_evaluations.val[k]! = out0.gemini_a_evaluations.val[k]!) ∧
  (zk = true → ∀ k < 4,
    FV (ex.libra_poly_evals.val[k]!) (numAt pf (o + 2 * (n - 1) + n + k) : Sumcheck.F)) ∧
  out.shplonk_q.val = seg pf (o + 2 * (n - 1) + n + 4 * z zk) 2 ∧
  out.kzg_quotient.val = seg pf (o + 2 * (n - 1) + n + 4 * z zk + 2) 2

theorem libra_ev_spec (zk : Bool) :
    ultrahonk_core.proof.libra_evaluations zk ⦃ c => c.val = 4 * z zk ⦄ := by
  unfold ultrahonk_core.proof.libra_evaluations ultrahonk_core.types.LIBRA_EVALUATIONS
  cases zk <;> simp [Tx.zb]

/-- The opening stage reads `LO` from word `o`. -/
theorem opening_spec (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader) (zk : Bool)
    (n : Usize) (pf : Slice U8) (out : CP) (extra : CZ) (o : ℕ) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 25) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 2 * (n.val - 1) + n.val + 4 * z zk + 4) ≤ pf.length) :
    ultrahonk_core.proof.Reader.opening HC rd h zk n pf out extra ⦃ res _rd' out' ex' =>
      match res with
      | .Ok () => firstErr h.bad pf.val (LO zk n.val) o = none ∧
          out' = { out with
            gemini_fold_comms := out'.gemini_fold_comms,
            gemini_a_evaluations := out'.gemini_a_evaluations,
            shplonk_q := out'.shplonk_q, kzg_quotient := out'.kzg_quotient } ∧
          ex' = { extra with libra_poly_evals := ex'.libra_poly_evals } ∧
          CO zk n.val pf.val o out out' ex'
      | .Err e => firstErr h.bad pf.val (LO zk n.val) o = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.opening
  have hz := z_le zk
  have hpl : pf.length = pf.val.length := rfl
  simp only [LO]
  step as ⟨m, hm⟩
  step with points_spec h rd pf out.gemini_fold_comms m o (by simp; omega) hp (by omega) as
    ⟨r0, rd1, a0, h0⟩
  rcases r0 with _ | e
  swap
  · berr; exact h0.1 ▸ (hm ▸ rep_p_some _ h0.2)
  obtain ⟨f0, p1, v0, fr0⟩ := h0
  rw [hm] at f0 p1 v0 fr0
  bok
  rw [fe_none _ (rep_p_none f0) (o' := o + 2 * (n.val - 1)) (by rw [W_rep_p])]
  step with frs_spec rd1 pf out.gemini_a_evaluations n (o + 2 * (n.val - 1)) (by simp; omega)
    p1 (by omega) as ⟨r1, rd2, a1, h1⟩
  rcases r1 with _ | e
  swap
  · berr; exact h1.1 ▸ rep_s_some _ h1.2
  obtain ⟨f1, p2, v1, fr1⟩ := h1
  bok
  rw [fe_none _ (rep_s_none f1) (o' := o + 2 * (n.val - 1) + n.val) (by rw [W_rep_s])]
  step with libra_ev_spec zk as ⟨c, hc⟩
  step with frs_spec rd2 pf extra.libra_poly_evals c (o + 2 * (n.val - 1) + n.val)
    (by simp; omega) p2 (by omega) as ⟨r2, rd3, a2, h2⟩
  rcases r2 with _ | e
  swap
  · berr; exact h2.1 ▸ (hc ▸ rep_s_some _ h2.2)
  obtain ⟨f2, p3, v2, -⟩ := h2
  rw [hc] at f2 p3 v2
  bok
  rw [fe_none _ (rep_s_none f2) (o' := o + 2 * (n.val - 1) + n.val + 4 * z zk) (by rw [W_rep_s])]
  step with g1_spec h rd3 pf (o + 2 * (n.val - 1) + n.val + 4 * z zk) p3 (by omega) as
    ⟨r3, rd4, p4, h3⟩
  rcases r3 with v3 | e
  swap
  · berr; exact h3.1 ▸ fe_cons_err _ h3.2
  obtain ⟨hv3, hg3⟩ := h3
  bok
  rw [fe_cons_ok (i := .p) _ hg3, show It.w .p = 2 from rfl]
  step with g1_spec h rd4 pf (o + 2 * (n.val - 1) + n.val + 4 * z zk + 2) p4 (by omega) as
    ⟨r4, rd5, p5, h4⟩
  rcases r4 with v4 | e
  swap
  · berr; exact h4.1 ▸ fe_cons_err _ h4.2
  obtain ⟨hv4, hg4⟩ := h4
  berr
  refine ⟨by rw [fe_cons_ok (i := .p) _ hg4]; rfl, trivial, trivial, v0, fr0, v1, fr1,
    fun hzk k hk => ?_, hv3, hv4⟩
  subst hzk
  simpa using v2 k (by simp [Tx.zb]; omega)

/-- Words of a proof: the pairing object and the three stages. -/
def Tot (zk : Bool) (n : ℕ) : ℕ :=
  8 + (16 + 5 * z zk) + (n * cnt zk + 41 + 6 * z zk) + (2 * (n - 1) + n + 4 * z zk + 4)

/-- `log_n` is in range and the proof has its length. -/
def LenOk (zk : Bool) (n len : ℕ) : Prop := 1 ≤ n ∧ n ≤ 25 ∧ len = 32 * Tot zk n

open Classical in
/-- The error of the model parser on `pf`, whose limbs are `L`, if any. -/
noncomputable def loadErr (bad : Slice (Array U8 64#usize)) (zk : Bool) (n : ℕ) (pf : List U8)
    (L : L8) : Option PE :=
  if LenOk zk n pf.length then
    match ppErr bad L with
    | some e => some e
    | none => firstErr bad pf (LW zk ++ (LS zk n ++ LO zk n)) 8
  else some .ProofLength

/-- Word where the sumcheck stage starts. -/
def oS (zk : Bool) : ℕ := 24 + 5 * z zk

/-- Word where the opening stage starts. -/
def oO (zk : Bool) (n : ℕ) : ℕ := oS zk + n * cnt zk + 41 + 6 * z zk

/-- Coefficient `k` of round `i`. -/
noncomputable def mR (zk : Bool) (n : ℕ) (pf : List U8) (i k : ℕ) : ℕ :=
  if i < n ∧ k < cnt zk then numAt pf (oS zk + i * cnt zk + k) else 0

/-- Gemini fold commitment `k`. -/
def mF (zk : Bool) (n : ℕ) (pf : List U8) (k : ℕ) : List U8 :=
  if k < n - 1 then seg pf (oO zk n + 2 * k) 2 else Z64

/-- Gemini evaluation `k`. -/
noncomputable def mA (zk : Bool) (n : ℕ) (pf : List U8) (k : ℕ) : ℕ :=
  if k < n then numAt pf (oO zk n + 2 * (n - 1) + k) else 0

/-- A parsed core proof holds the model's values. -/
def CoreOut (zk : Bool) (n : ℕ) (pf : List U8) (L : L8) (out : CP) : Prop :=
  ∃ ex : CZ, out.zk = (if zk then some ex else none) ∧
  (∀ k < 8, FV (out.pairing_point_object.val[k]!)
    (Consistency.Core.beNum (lim L k) : Sumcheck.F)) ∧
  CW zk pf 8 out ex ∧
  (∀ i < 25, ∀ k < 9, Valid (rc out.sumcheck_univariates i k) ∧
    Sumcheck.pv (rc out.sumcheck_univariates i k) = (mR zk n pf i k : Sumcheck.F)) ∧
  (∀ k < 41, FV (out.sumcheck_evaluations.val[k]!)
    (numAt pf (oS zk + n * cnt zk + z zk + k) : Sumcheck.F)) ∧
  (zk = true → FV ex.gemini_masking_eval (numAt pf (oS zk + n * cnt zk) : Sumcheck.F) ∧
    FV ex.libra_evaluation (numAt pf (oS zk + n * cnt zk + 42) : Sumcheck.F) ∧
    pk ex.libra_commitments 1 = seg pf (oS zk + n * cnt zk + 43) 2 ∧
    pk ex.libra_commitments 2 = seg pf (oS zk + n * cnt zk + 45) 2) ∧
  (∀ k < 24, pk out.gemini_fold_comms k = mF zk n pf k) ∧
  (∀ k < 25, FV (out.gemini_a_evaluations.val[k]!) (mA zk n pf k : Sumcheck.F)) ∧
  (zk = true → ∀ k < 4, FV (ex.libra_poly_evals.val[k]!)
    (numAt pf (oO zk n + 2 * (n - 1) + n + k) : Sumcheck.F)) ∧
  out.shplonk_q.val = seg pf (oO zk n + 2 * (n - 1) + n + 4 * z zk) 2 ∧
  out.kzg_quotient.val = seg pf (oO zk n + 2 * (n - 1) + n + 4 * z zk + 2) 2

/-- The entries `load_proof` may leave unread are zero or at infinity. -/
def Empty0 (out : CP) : Prop :=
  (∀ i < 25, ∀ k < 9, Valid (rc out.sumcheck_univariates i k) ∧
    Sumcheck.pv (rc out.sumcheck_univariates i k) = 0) ∧
  (∀ k < 24, pk out.gemini_fold_comms k = Z64) ∧
  (∀ k < 25, FV (out.gemini_a_evaluations.val[k]!) 0)

theorem core_proof_fields_spec (zk : Bool) (n : Usize) (h1 : 1 ≤ n.val) (h25 : n.val ≤ 25) :
    ultrahonk_core.proof.proof_fields zk n ⦃ v => v.val = Tot zk n.val ⦄ := by
  unfold ultrahonk_core.proof.proof_fields ultrahonk_core.types.NUMBER_OF_ENTITIES_ZK
    ultrahonk_core.types.NUMBER_OF_ENTITIES ultrahonk_core.types.NUMBER_OF_WITNESS_ENTITIES
    ultrahonk_core.types.PAIRING_POINTS_SIZE ultrahonk_core.types.LIBRA_COMMITMENTS
    ultrahonk_core.types.LIBRA_EVALUATIONS ultrahonk_core.types.NUM_MASKING_POLYNOMIALS
    ultrahonk_core.proof.batched_relation_partial_length
    ultrahonk_core.types.ZK_BATCHED_RELATION_PARTIAL_LENGTH
    ultrahonk_core.types.BATCHED_RELATION_PARTIAL_LENGTH
  have hsv : (core.num.Usize.saturating_sub n 1#usize).val = n.val - 1 := by
    simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val]
    simp only [BitVec.toNat_ofNat, Nat.zero_max]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.bv.isLt)
  simp only [lift, bind_ok]
  cases zk
  · simp only [Bool.false_eq_true, ite_false, bind_ok]
    step*
    simp_all [Tot, cnt, Tx.zb]; omega
  · simp only [ite_true, bind_ok]
    step*
    simp_all [Tot, cnt, Tx.zb]; omega

/-- Some limbs. -/
abbrev L0 : L8 := Array.repeat 8#usize (Array.repeat 32#usize 0#u8)

theorem zk_part_spec (zk : Bool) (ex : CZ) :
    ultrahonk_core.proof.zk_part zk ex ⦃ o => o = if zk then some ex else none ⦄ := by
  unfold ultrahonk_core.proof.zk_part; cases zk <;> simp

theorem cfe : ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N = 25#usize := by
  unfold ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N; rfl

/-- The core `load_proof` with `HostLog`, from a proof whose unread entries are zero. -/
theorem load_proof_spec (h : host_log.HostLog) (zk : Bool) (n : Usize) (pf : Slice U8)
    (out : CP) (hE : Empty0 out) :
    ultrahonk_core.proof.load_proof HC h zk n pf out ⦃ res out' =>
      ∃ L : L8, (LenOk zk n.val pf.val.length → ∀ k < 8, (lim L k).val = seg pf.val k 1) ∧
      match res with
      | .Ok () => loadErr h.bad zk n.val pf.val L = none ∧ CoreOut zk n.val pf.val L out'
      | .Err e => loadErr h.bad zk n.val pf.val L = some e ⦄ := by
  unfold ultrahonk_core.proof.load_proof
  have hpl : pf.length = pf.val.length := rfl
  have hz := z_le zk
  rw [cfe]
  split
  · rename_i h0
    have : n.val = 0 := by simp [h0]
    simp only [spec_ok, uncurry']
    exact ⟨L0, fun hL => by unfold LenOk at hL; omega, by simp [loadErr, LenOk, this]⟩
  rename_i h0
  have hn1 : 1 ≤ n.val := by
    have : n.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    omega
  split
  · rename_i h25
    have : 25 < n.val := by scalar_tac
    simp only [spec_ok, uncurry']
    have hL : ¬ LenOk zk n.val pf.val.length := fun hL => by unfold LenOk at hL; omega
    exact ⟨L0, fun hL' => absurd hL' hL, by simp [loadErr, hL]⟩
  rename_i h25
  have hn : n.val ≤ 25 := by scalar_tac
  step with core_proof_fields_spec zk n hn1 hn as ⟨v, hv⟩
  rw [fes]
  have hTb : Tot zk n.val ≤ 400 := by unfold Tot cnt; have := Nat.mul_le_mul_right (8 + z zk) hn; omega
  have hb : v.val * (32#usize).val ≤ Usize.max := by rw [hv]; scalar_tac
  step as ⟨i2, hi2⟩
  split
  · rename_i hne
    have : pf.val.length ≠ 32 * Tot zk n.val := by
      intro e
      have : pf.len = i2 := UScalar.eq_of_val_eq (by simp only [Slice.len_val]; rw [hi2, hv]; omega)
      simp [this] at hne
    simp only [spec_ok, uncurry']
    exact ⟨L0, fun hL => by unfold LenOk at hL; omega, by simp [loadErr, LenOk, this]⟩
  rename_i heq
  have hlen : pf.val.length = 32 * Tot zk n.val := by
    have : pf.val.length = i2.val := by simpa using heq
    rw [this, hi2, hv]; ring
  have hLen : LenOk zk n.val pf.val.length := ⟨hn1, hn, hlen⟩
  have hT : Tot zk n.val = 8 + (16 + 5 * z zk) + (n.val * cnt zk + 41 + 6 * z zk) +
      (2 * (n.val - 1) + n.val + 4 * z zk + 4) := rfl
  simp only [ultrahonk_core.proof.ZkProof.empty, HC, host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64,
    host_log.Bytes64.Insts.CoreCloneClone, host_log.Bytes64.Insts.CoreCloneClone.clone,
    ultrahonk_core.field.Fr.zero_array, bind_ok]
  step with pairing_object_spec h { pos := 0#usize } pf rfl (by omega) as ⟨r0, rd1, hp1, L, hL, h0⟩
  have hLE : loadErr h.bad zk n.val pf.val L = match ppErr h.bad L with
      | some e => some e
      | none => firstErr h.bad pf.val (LW zk ++ (LS zk n.val ++ LO zk n.val)) 8 := by
    simp [loadErr, hLen]
  rcases r0 with a | e
  swap
  · berr
    exact ⟨L, fun _ => hL, by rw [hLE, h0]⟩
  obtain ⟨hpp, hppo⟩ := h0
  rw [hpp] at hLE
  simp only at hLE
  bok
  step with witnesses_spec h rd1 zk pf { out with pairing_point_object := a } _ 8 hp1
    (by omega) as ⟨r1, rd2, out1, ex1, h1⟩
  rcases r1 with _ | e
  swap
  · berr; exact ⟨L, fun _ => hL, by rw [hLE]; exact fe_some _ h1⟩
  obtain ⟨f1, p2, fr1, -, cw⟩ := h1
  bok
  rw [fe_none _ f1 (o' := oS zk) (by rw [W_LW]; unfold oS; omega)] at hLE
  step with sumcheck_spec h rd2 zk n pf out1 ex1 (oS zk) hn (by rw [p2]; unfold oS; ring)
    (by unfold oS; omega) as ⟨r2, rd3, out2, ex2, h2⟩
  rcases r2 with _ | e
  swap
  · berr; exact ⟨L, fun _ => hL, by rw [hLE]; exact fe_some _ h2⟩
  obtain ⟨f2, p3, fr2, fx2, pk2, cs⟩ := h2
  bok
  rw [fe_none _ f2 (o' := oO zk n.val) (by rw [W_LS]; unfold oO; omega)] at hLE
  step with opening_spec h rd3 zk n pf out2 ex2 (oO zk n.val) hn1 hn
    (by rw [p3]; unfold oO; ring) (by unfold oO oS; omega) as ⟨r3, rd4, out3, ex3, h3⟩
  rcases r3 with _ | e
  swap
  · berr; exact ⟨L, fun _ => hL, by rw [hLE]; exact h3⟩
  obtain ⟨f3, fr3, fx3, co⟩ := h3
  bok
  step with zk_part_spec zk ex3 as ⟨o, ho⟩
  refine ⟨L, fun _ => hL, by rw [hLE]; exact f3, ex3, ho, ?_⟩
  obtain ⟨cs1, cs2, cs3, cs4⟩ := cs
  obtain ⟨co1, co2, co3, co4, co5, co6, co7⟩ := co
  have su3 : out3.sumcheck_univariates = out2.sumcheck_univariates := congrArg (·.sumcheck_univariates) fr3
  have se3 : out3.sumcheck_evaluations = out2.sumcheck_evaluations := congrArg (·.sumcheck_evaluations) fr3
  have su1 : out1.sumcheck_univariates = out.sumcheck_univariates := congrArg (·.sumcheck_univariates) fr1
  have gf2 : out2.gemini_fold_comms = out1.gemini_fold_comms := congrArg (·.gemini_fold_comms) fr2
  have gf1 : out1.gemini_fold_comms = out.gemini_fold_comms := congrArg (·.gemini_fold_comms) fr1
  have ga2 : out2.gemini_a_evaluations = out1.gemini_a_evaluations := congrArg (·.gemini_a_evaluations) fr2
  have ga1 : out1.gemini_a_evaluations = out.gemini_a_evaluations := congrArg (·.gemini_a_evaluations) fr1
  have pp : out3.pairing_point_object = a :=
    (congrArg (·.pairing_point_object) fr3).trans ((congrArg (·.pairing_point_object) fr2).trans
      (congrArg (·.pairing_point_object) fr1))
  have lc3 : ex3.libra_commitments = ex2.libra_commitments := congrArg (·.libra_commitments) fx3
  obtain ⟨hE1, hE2, hE3⟩ := hE
  refine ⟨by simp only; rw [pp]; exact hppo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, co6, co7⟩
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
    · obtain ⟨d1, d2, d3, d4⟩ := c9 hzk
      refine ⟨by rw [← d1, fx3, fx2], by rw [← d2, lc3, pk2], ?_, ?_⟩
      · rw [fx3, fx2]; exact d3
      · rw [fx3, fx2]; exact d4
  · intro i hi k hk
    simp only
    rw [su3]
    by_cases hik : i < n.val ∧ k < cnt zk
    · obtain ⟨v1, v2⟩ := cs1 i hik.1 k hik.2
      refine ⟨v1, ?_⟩
      simp only [mR, hik, and_self, ↓reduceIte]
      rw [Sumcheck.pv, v2]
    · rw [cs2 i k (by omega), su1]
      simp only [mR, hik, ↓reduceIte, Nat.cast_zero]
      exact hE1 i hi k hk
  · intro k hk; simp only; rw [se3]; exact cs3 k hk
  · intro hzk
    obtain ⟨d1, d2, d3, d4⟩ := cs4 hzk
    refine ⟨by rw [fx3]; exact d1, by rw [fx3]; exact d2, by rw [lc3]; exact d3, by rw [lc3]; exact d4⟩
  · intro k hk
    simp only [mF]
    split
    · exact co1 k (by assumption)
    · simp only [pk]; rw [co2 k (by omega), gf2, gf1]; exact hE2 k hk
  · intro k hk
    simp only [mA]
    split
    · exact co3 k (by assumption)
    · rw [co4 k (by omega), ga2, ga1, Nat.cast_zero]; exact hE3 k hk
  · exact co5

end Parser
