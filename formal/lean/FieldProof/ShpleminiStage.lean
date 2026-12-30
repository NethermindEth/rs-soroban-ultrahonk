import FieldProof.ClaimsShplemini
import FieldProof.KeyParseStage
/-! The Shplemini stage on the outputs of the earlier stages: both parsers' proofs, both
transcripts and both keys hold the same model values, so the two sides agree. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Sumcheck (F)
open Core (Rep HI)
open Parser (CoreOut RefOut numAt mA mF oS oO cnt pk rk)
open Tx (chal uV CoreT RefT)

/-- The model's scalars, read from the proof bytes `pf` and the transcript digests `D`. -/
noncomputable def stageScalars (zk : Bool) (n : ℕ) (pf : List U8)
    (D : Slice (Array U8 32#usize)) : Scalars where
  zk := zk
  n := n
  e k := (numAt pf (oS zk + n * cnt zk + Tx.zb zk + k) : F)
  a k := (mA zk n pf k : F)
  u := uV D zk n
  rho := (chal D (6 + Tx.zb zk + n) : F)
  R := (chal D (7 + Tx.zb zk + n) : F)
  nu := (chal D (8 + Tx.zb zk + n) : F)
  z := (chal D (9 + Tx.zb zk + n) : F)
  me := (numAt pf (oS zk + n * cnt zk) : F)
  L k := (numAt pf (oO zk n + 2 * (n - 1) + n + k) : F)
  le := (numAt pf (oS zk + n * cnt zk + 42) : F)

/-- The model's points, as develop's parser and key loader return them. -/
def stagePoints (rp : reference_transcript.Proof) (vk : reference_shplemini.VerificationKey) :
    Points where
  q := rp.shplonk_q
  kzg := rp.kzg_quotient
  vk k := vk.commitments.val[k]!
  wit := witPoint rp
  fold k := rp.gemini_fold_comms.val[k]!
  mask := match rp.zk with
    | some x => x.gemini_masking_poly
    | none => zeroPoint
  libra k := match rp.zk with
    | some x => x.libra_commitments.val[k]!
    | none => zeroPoint

theorem point_ext {a b : Point} {l : List U8} (ha : a.val = l) (hb : b.val = l) : a = b :=
  Std.Array.ext _ _ (ha.trans hb.symm)

variable {zk : Bool} {n : ℕ} {pf : List U8} {D : Slice (Array U8 32#usize)}
  {rp : reference_transcript.Proof} {vk' : reference_shplemini.VerificationKey}

/-- Develop's inputs hold the stage's model values. -/
theorem repRef_of {L : Parser.L8} {tp' : reference_transcript.Transcript}
    (hp : RefOut zk n pf L rp) (ht : RefT D zk n tp') (hn : n = vk'.log_circuit_size.val) :
    RepRef (stageScalars zk n pf D) (stagePoints rp vk') rp vk' tp' := by
  obtain ⟨ex, hz, -, -, -, he, hme, -, ha, hL, -, -⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, hu, h1, h2, h3, h4⟩ := ht
  refine ⟨?_, hn, he, ha, hu, h1, h2, h3, h4, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun x hx => ?_⟩
  · show zk = rp.zk.isSome
    rw [hz]; cases zk <;> rfl
  · cases zk with
    | false => rw [hz] at hx; cases hx
    | true =>
      have hx' : x = ex := by rw [hz] at hx; simpa using hx.symm
      subst hx'
      obtain ⟨m1, m2, -, -⟩ := hme rfl
      refine ⟨?_, m1, fun k hk => ?_, m2, hL rfl⟩
      · simp only [stagePoints, hx]
      · simp only [stagePoints, hx]

/-- The core's inputs hold the same model values. -/
theorem rep_of {L L' : Parser.L8} {cp : Parser.CP}
    {tp : ultrahonk_core.types.Transcript} {kf : List U8}
    {vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64}
    (hc : CoreOut zk n pf L cp) (hp : RefOut zk n pf L' rp) (ht : CoreT D zk n tp)
    (hk : Vk.CoreVk kf vk) (hk' : Vk.RefVk kf vk') :
    Rep (stageScalars zk n pf D) (stagePoints rp vk') cp vk.commitments tp := by
  obtain ⟨ex, hz, -, hw, -, he, hme, hf, ha, hL, hq, hkz⟩ := hc
  obtain ⟨ex', hz', -, hw', -, -, hme', hf', -, -, hq', hkz'⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, -, hu, h1, h2, h3, h4⟩ := ht
  obtain ⟨-, -, -, hv⟩ := hk
  obtain ⟨-, -, -, hv'⟩ := hk'
  obtain ⟨w1, w2, w3, wc, wt, w4, wi, wz, wm⟩ := hw
  obtain ⟨w1', w2', w3', wc', wt', w4', wi', wz', wm'⟩ := hw'
  refine ⟨?_, he, ha, hu, h1, h2, h3, h4, point_ext hq hq', point_ext hkz hkz',
    fun k hk => point_ext (hv k hk) (hv' k hk), point_ext w1 w1', point_ext w2 w2',
    point_ext w3 w3', point_ext w4 w4', point_ext wz wz', point_ext wi wi', point_ext wc wc',
    point_ext wt wt', fun k hk => point_ext (hf k hk) (hf' k hk), fun x hx => ?_⟩
  · show zk = cp.zk.isSome
    rw [hz]; cases zk <;> rfl
  · cases zk with
    | false => rw [hz] at hx; cases hx
    | true =>
      have hx' : x = ex := by rw [hz] at hx; simpa using hx.symm
      subst hx'
      have hr : rp.zk = some ex' := hz'
      obtain ⟨m1, m2, m3, m4⟩ := hme rfl
      obtain ⟨-, -, m3', m4'⟩ := hme' rfl
      obtain ⟨g, l0, -, -⟩ := wm rfl
      obtain ⟨g', l0', -⟩ := wm' rfl
      refine ⟨?_, m1, fun k hk => ?_, m2, hL rfl⟩
      · simp only [stagePoints, hr]; exact point_ext g g'
      · simp only [stagePoints, hr]
        interval_cases k
        · exact point_ext l0 l0'
        · exact point_ext m3 m3'
        · exact point_ext m4 m4'

/-- The Shplemini stage of the final theorem. `tp` and `tp'` are the transcripts with any
public-input delta, which this stage does not read. -/
theorem shplemini_of_stages (l1 l2 : HL) (hl : SameLog l1 l2)
    (hc : l1.calls.val.length < Usize.max) (hh : l1.hints.val.length < Usize.max)
    (hu : l1.points_used.val < Usize.max) {L L' : Parser.L8} {cp : Parser.CP}
    {tp : ultrahonk_core.types.Transcript} {tp' : reference_transcript.Transcript} {kf : List U8}
    {vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64}
    (hp : CoreOut zk n pf L cp) (hp' : RefOut zk n pf L' rp) (ht : CoreT D zk n tp)
    (ht' : RefT D zk n tp') (hk : Vk.CoreVk kf vk) (hk' : Vk.RefVk kf vk')
    (hn : n = vk.log_circuit_size.val) (rel : ultrahonk_core.types.RelationParameters)
    (rel' : reference_transcript.RelationParameters) :
    ultrahonk_core.shplemini.verify_shplemini HI l1 cp vk.log_circuit_size vk.commitments
      { tp with rel_params := rel } genPoint ⦃ a ours =>
      reference_shplemini.verify_shplemini l2 rp vk' { tp' with rel_params := rel' }
        ⦃ b theirs =>
        Joined cp.kzg_quotient l1 l2 a ours b theirs ∧ Frame l1 ours ∧
          GrowsByOne l1 ours ⦄ ⦄ := by
  have h := rep_of hp hp' ht hk hk'
  have h' := repRef_of (vk' := vk') hp' ht' (hn.trans (hk.1.trans hk'.1.symm))
  exact shplemini_stage _ _ cp vk.commitments { tp with rel_params := rel }
    ⟨h.zk, h.e, h.a, h.u, h.rho, h.R, h.nu, h.z, h.q, h.kzg, h.vk, h.w0, h.w1, h.w2, h.w3, h.w4,
      h.w5, h.w6, h.w7, h.fold, h.zkp⟩ vk.log_circuit_size hn rp vk'
    { tp' with rel_params := rel' }
    ⟨h'.zk, h'.n, h'.e, h'.a, h'.u, h'.rho, h'.R, h'.nu, h'.z, h'.q, h'.kzg, h'.vk, h'.wit,
      h'.fold, h'.zkp⟩ l1 l2 hl hc hh hu

end Shplemini
