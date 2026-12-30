import FieldProof.TranscriptCoreSum
/-! What the reference side of the transcript (`src/reference_transcript.rs`) gives: the
decoded proof `PP` that develop's `load_proof` returns, and the challenges `RefT` that develop's
`generate_transcript` derives. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv)
open Claims (U4)

/-- The scalar `x` encodes to word `o` of `pf`. -/
def PW (pf : List U8) (o : ℕ) (x : U4) : Prop := be32 (u256 x) = seg pf o 1

/-- The point `p` is words `o` and `o + 1` of `pf`. -/
def PG (pf : List U8) (o : ℕ) (p : Array U8 64#usize) : Prop := p.val = seg pf o 2

/-- The parts of a ZK proof that the transcript reads, at their words of `pf`. -/
def PZ (n : ℕ) (pf : List U8) (Z : reference_transcript.ZkProof) : Prop :=
  PG pf 8 Z.gemini_masking_poly ∧ PG pf (a0 true + 10) (Z.libra_commitments.val[0]!) ∧
  PW pf (a0 true + 12) Z.libra_sum ∧ PW pf (e0 true n) Z.gemini_masking_eval ∧
  PW pf (e0 true n + 42) Z.libra_evaluation ∧
  PG pf (e0 true n + 43) (Z.libra_commitments.val[1]!) ∧
  PG pf (e0 true n + 45) (Z.libra_commitments.val[2]!) ∧
  ∀ l < 4, PW pf (g0 true n + n + l) (Z.libra_poly_evals.val[l]!)

/-- The decoded proof `P` holds the elements of `pf` that the transcript reads, at their words
for the flavour `zk` and `n` sumcheck rounds. -/
def PP (zk : Bool) (n : ℕ) (pf : List U8) (P : reference_transcript.Proof) : Prop :=
  (∀ k < 8, PW pf k (P.pairing_point_object.val[k]!)) ∧
  PG pf (8 + 2 * zb zk) P.w1 ∧ PG pf (10 + 2 * zb zk) P.w2 ∧ PG pf (12 + 2 * zb zk) P.w3 ∧
  PG pf (a0 zk) P.lookup_read_counts ∧ PG pf (a0 zk + 2) P.lookup_read_tags ∧
  PG pf (a0 zk + 4) P.w4 ∧ PG pf (a0 zk + 6) P.lookup_inverses ∧ PG pf (a0 zk + 8) P.z_perm ∧
  (∀ i < n, ∀ j < ulen zk,
    PW pf (u0 zk + ulen zk * i + j) ((P.sumcheck_univariates.val[i]!).val[j]!)) ∧
  (∀ e < 41, PW pf (e0 zk n + zb zk + e) (P.sumcheck_evaluations.val[e]!)) ∧
  (∀ f < n - 1, PG pf (f0 zk n + 2 * f) (P.gemini_fold_comms.val[f]!)) ∧
  (∀ a < n, PW pf (g0 zk n + a) (P.gemini_a_evaluations.val[a]!)) ∧
  PG pf (h0 zk n) P.shplonk_q ∧
  (match P.zk with
    | none => zk = false
    | some Z => zk = true ∧ PZ n pf Z)

/-- The reference value `x` is canonical and equals `v`. -/
def RV (x : U4) (v : F) : Prop := u256 x < r ∧ (u256 x : F) = v

/-- The reference transcript `t` holds the model challenges, as `CoreT` states them for the
core. -/
def RefT (D : Slice (Array U8 32#usize)) (zk : Bool) (n : ℕ)
    (t : reference_transcript.Transcript) : Prop :=
  RV t.rel_params.eta (chal D 0 : F) ∧ RV t.rel_params.rom_logup_gamma (chal D 1 : F) ∧
  RV t.rel_params.beta (chal D 2 : F) ∧ RV t.rel_params.gamma (chal D 3 : F) ∧
  (∀ i < 30, RV (t.alphas.val[i]!) (alphaV D i)) ∧
  (∀ j < 25, RV (t.gate_challenges.val[j]!) (gateV D n j)) ∧
  (match t.libra_challenge with
    | none => zk = false
    | some l => zk = true ∧ RV l (chal D 6 : F)) ∧
  (∀ j < 25, RV (t.sumcheck_u_challenges.val[j]!) (uV D zk n j)) ∧
  RV t.rho (chal D (6 + zb zk + n) : F) ∧ RV t.gemini_r (chal D (7 + zb zk + n) : F) ∧
  RV t.shplonk_nu (chal D (8 + zb zk + n) : F) ∧ RV t.shplonk_z (chal D (9 + zb zk + n) : F)

end Tx
