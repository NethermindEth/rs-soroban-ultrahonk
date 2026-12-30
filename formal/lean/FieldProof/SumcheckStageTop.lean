import FieldProof.StageRels
import FieldProof.SumcheckStageInputs
/-! The `sumcheck` field of `TopOutline.Stages`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace StageRels
open TopOutline (CP RP CT RT CK RV U4 Fr withDelta refWithDelta checkName)

/-- From related proofs, transcripts, deltas and keys, the core's `sumcheck` and develop's
`verify_sumcheck` both accept, or both reject with the error of the same name. -/
theorem sumcheck_field (zk : Bool) (n : Usize) (pf : Slice U8) (cp : CP) (rp : RP) (tp : CT)
    (tp' : RT) (d : Fr) (d' : U4) (vk : CK) (h : Fr) (w : RV) (hp : ProofRel zk n pf cp rp)
    (ht : TxRel zk n tp tp') (hd : DeltaRel d d') (hk : KeyRel vk h w)
    (hn : n.val = vk.log_circuit_size.val) :
    ultrahonk_core.verify.sumcheck cp (withDelta tp d) n ⦃ a =>
      reference_sumcheck.verify_sumcheck rp (refWithDelta tp' d') w.vk ⦃ b =>
        match a, b with
        | .Ok (), .Ok () => True
        | .Err e, .Err e' => checkName e = e'
        | _, _ => False ⦄ ⦄ := by
  obtain ⟨⟨-, L, -, hc, hr⟩, -⟩ := hp
  obtain ⟨D, tc, tr⟩ := ht
  obtain ⟨x, dc, dr⟩ := hd
  obtain ⟨k, hk⟩ := hk
  apply spec_mono (Sumcheck.Stage.sumcheck_stage_of zk n pf.val L cp rp hc hr D tp tp' tc tr
    d d' x dc dr w.vk (by rw [hn, hk.fields.1]))
  intro a ha
  apply spec_mono ha
  rintro b hb
  unfold Sumcheck.Stage.SameVerdict at hb
  rcases a with ⟨⟩ | e <;> rcases b with ⟨⟩ | e' <;> simp only at hb ⊢
  obtain ⟨rfl, rfl⟩ := hb
  rfl

end StageRels
