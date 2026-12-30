import FieldProof.TopOutline
import FieldProof.StageRels
import FieldProof.PublicInputsStage
import FieldProof.TranscriptParsed
/-! The transcript and public-input delta stages in the shape of the `tx` and `delta` fields of
`TopOutline.Stages`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace TopTx

open TopOutline (HL HI KI PI CC SameLog Small Frame)
open StageRels (KeyRel ProofRel TxRel DeltaRel PiOk)
open Rel.Core (FV)
open Sumcheck (F)

/-- develop's parser accepted `pf`, so its proof holds the words that the transcript reads. -/
theorem pp (l2 : HL) (zk : Bool) (n : Usize) (pf : Slice U8) (rp : TopOutline.RP)
    (hr : reference_proof.load_proof CC l2 zk n pf = ok (.Ok rp)) : Tx.PP zk n.val pf.val rp :=
  (Tx.pp_of_load l2 zk n pf rp hr).2.2.2

/-! ### Hints -/

/-- Reading bytes from the left is `beAcc`. -/
theorem foldl_beAcc (l : List U8) (m : ℕ) (hm : m ≤ l.length) :
    (l.take m).foldl (fun acc x => acc * 256 + x.val) 0 =
      PublicInputs.beAcc (fun k => (l[k]!).val) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, PublicInputs.beAcc]
    rw [getElem!_pos l m (by omega)]

theorem beNum_eq (b : Array U8 32#usize) : TopOutline.beNum b = Consistency.Core.beNum b := by
  rw [← PublicInputs.beAcc_32]
  have h := foldl_beAcc b.val 32 (by simp)
  rw [List.take_of_length_le (by simp)] at h
  exact h

/-- The outline's test of the hints is the Shplemini stage's. -/
theorem goodHints_iff (a : host_log.Answers) (m : ℕ) (H : List TopOutline.W4) :
    TopOutline.GoodHints a m H ↔ Shplemini.GoodHints a m H := by
  unfold TopOutline.GoodHints Shplemini.GoodHints
  refine forall_congr' fun k => forall_congr' fun w => imp_congr_right fun _ => ?_
  rw [beNum_eq]
  have e : TopOutline.wordsVal w = Shplemini.wordsVal w := rfl
  rw [e, ← Nat.cast_mul, ← Nat.cast_one (R := F), ZMod.natCast_eq_natCast_iff']
  have h1 : 1 % r = 1 := by unfold r; norm_num
  have h2 : TopOutline.r = r := by unfold TopOutline.r r; norm_num
  rw [h1, h2]

/-! ### The stages -/

theorem usize_big : 11064 ≤ Usize.max := by scalar_tac

/-- `tx` of `TopOutline.Stages`. -/
theorem tx (l1 l2 : HL) (hl : SameLog l1 l2) (hpi : l1.public_inputs.val.length ≤ 2 ^ 31)
    (B : ℕ) (hS : Small l1 B) (hB : B ≤ 10000) (zk : Bool) (n : Usize) (pf : Slice U8)
    (cp : TopOutline.CP) (rp : TopOutline.RP) (vk : TopOutline.CK) (h : TopOutline.Fr)
    (w : TopOutline.RV) (hP : ProofRel zk n pf cp rp)
    (hK : KeyRel vk h w)
    (_ : PiOk l1.public_inputs vk.num_public_inputs)
    (_ : n.val = vk.log_circuit_size.val) :
    ultrahonk_core.transcript.generate_transcript KI l1 zk pf h n ⦃ tp ours =>
      reference_transcript.generate_transcript KI l2 rp l2.public_inputs w.vk_hash n
        ⦃ tp' theirs =>
        Frame l1 ours ∧ ours.hints = l1.hints ∧ theirs.hints = l2.hints ∧
        SameLog ours theirs ∧
        (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
        Small ours (B + 1000) ∧ TxRel zk n tp tp' ⦄ ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  obtain ⟨⟨⟨hn1, hn, hlen⟩, -⟩, hPP⟩ := hP
  obtain ⟨pk, -, -, -, hf, hlt⟩ := hK
  have hbig := usize_big
  have hpl : l1.public_inputs.length = l1.public_inputs.val.length := rfl
  have ep : l2.public_inputs = l1.public_inputs := by unfold SameLog at hl; rw [hl]
  rw [ep]
  apply spec_mono (Tx.transcript_stage l1 l2 hl (by scalar_tac) (by omega) (by omega) zk pf n hn1
    hn (by rw [Tx.tot_pwords] at hlen; exact hlen) rp hPP h w.vk_hash ⟨_, hf, hlt, rfl⟩)
  rintro ⟨tp, ours⟩ h1
  apply spec_mono h1
  rintro ⟨tp', theirs⟩ ⟨⟨ins, hil, ⟨e1, c1, d1⟩, ⟨e2, c2, d2⟩⟩, hs, hc⟩
  have hh : ours.hints = l1.hints := by rw [e1]
  have hp : ours.points_used = l1.points_used := by rw [e1]
  have hq : ours.pairings_used = l1.pairings_used := by rw [e1]
  refine ⟨⟨by rw [e1], by rw [e1], by rw [e1]⟩, hh, by rw [e2], hs, ⟨_, c1, c2⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, hc⟩
  · rw [c1, List.length_append]; simp only [Tx.kcalls, List.length_map]; omega
  · rw [hh]; omega
  · omega
  · rw [hp]; omega
  · rw [hq]; omega

/-- `words_ok` of `TopOutline.Stages`. -/
theorem words_ok (pi : Slice U8) : ∃ v, reference_verify.whole_words pi = ok v := by
  obtain ⟨v, hv, -⟩ := TopOutline.spec_ex (PublicInputs.whole_words_spec pi)
  exact ⟨v, hv⟩

/-- `delta` of `TopOutline.Stages`. -/
theorem delta (l1 l2 : HL) (hl : SameLog l1 l2) (B : ℕ) (hS : Small l1 B) (hB : B ≤ 10000)
    (zk : Bool) (n : Usize) (pf : Slice U8) (cp : TopOutline.CP) (rp : TopOutline.RP)
    (tp : TopOutline.CT) (tp' : TopOutline.RT) (vk : TopOutline.CK) (h : TopOutline.Fr)
    (w : TopOutline.RV) (v : alloc.vec.Vec (Array U8 32#usize))
    (hP : ProofRel zk n pf cp rp) (hT : TxRel zk n tp tp') (hK : KeyRel vk h w)
    (hpi : PiOk l1.public_inputs vk.num_public_inputs)
    (hv : reference_verify.whole_words l2.public_inputs = ok v) :
    ultrahonk_core.public_inputs.compute_public_input_delta HI PI l1 cp.pairing_point_object
      tp.rel_params.beta tp.rel_params.gamma vk.pub_inputs_offset ⦃ d ours =>
      reference_public_inputs.compute_public_input_delta (alloc.vec.Vec.deref v)
        rp.pairing_point_object tp'.rel_params.beta tp'.rel_params.gamma
        w.vk.pub_inputs_offset ⦃ d' =>
        ∃ H, SameLog ours l2 ∧ ours.hints.val = l1.hints.val ++ H ∧ Frame l1 ours ∧
          Small ours (B + 1000) ∧
          (TopOutline.GoodHints l1.answers l1.hints.val.length H →
            match d, d' with
            | some x, .Ok y => DeltaRel x y
            | none, .Err e => e = .InvertOfZero
            | _, _ => False) ∧
          (¬ TopOutline.GoodHints l1.answers l1.hints.val.length H → d = none) ⦄ ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  obtain ⟨pk, hkr⟩ := hK
  have hbig := usize_big
  have ep : l2.public_inputs = l1.public_inputs := by unfold SameLog at hl; rw [hl]
  rw [ep] at hv
  rw [← hkr.fields.2.2.2.2]
  apply spec_mono (PublicInputs.delta_stage l1 l2 hl hpi.1.1 (by omega) cp.pairing_point_object
    rp.pairing_point_object (fun k hk => hP.limbs k hk) _ _ _ _
    (Tx.Challenges.same hT).beta (Tx.Challenges.same hT).gamma vk.pub_inputs_offset v hv)
  rintro ⟨d, ours⟩ h1
  apply spec_mono h1
  rintro d' ⟨H, hH, e1, hh, hs, hg, hb⟩
  have a1 : ours.calls = l1.calls := by rw [e1]
  have a2 : ours.digests_used = l1.digests_used := by rw [e1]
  have a3 : ours.points_used = l1.points_used := by rw [e1]
  have a4 : ours.pairings_used = l1.pairings_used := by rw [e1]
  refine ⟨H, hs, hh, ⟨by rw [e1], by rw [e1], by rw [e1]⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun h => hg ((goodHints_iff _ _ _).mp h), fun h => hb fun h' => h ((goodHints_iff _ _ _).mpr h')⟩
  · rw [a1]; omega
  · rw [hh, List.length_append]; omega
  · rw [a2]; omega
  · rw [a3]; omega
  · rw [a4]; omega

end TopTx
