import FieldProof.TopCheck
import FieldProof.StageFields
import FieldProof.SumcheckStageTop
import FieldProof.ShpleminiStage
import FieldProof.StageFold
/-! The claim of `src/verify_checks.rs`: the optimised verifier equals develop's, for every input.
`stages` holds the lemma of every stage, and `check_verify_of_stages` joins them. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace StageRels
open TopOutline

theorem same_result (kzg : Pt) (a : core.result.Result Pt ultrahonk_core.CheckError)
    (b : core.result.Result (Pt × Pt) reference_error.VerifyError)
    (h : Shplemini.SameResult kzg a b) : SameResult kzg a b := by
  rcases a with p | e
  · exact h
  · cases e <;> exact h

/-- Shplemini, P0 and P1. -/
theorem shplemini_field (l1 l2 : HL) (hl : SameLog l1 l2) (B : ℕ) (hS : Small l1 B)
    (hB : B ≤ 10000) (zk : Bool) (n : Usize) (pf : Slice U8) (cp : CP) (rp : RP) (tp : CT)
    (tp' : RT) (d : Fr) (d' : U4) (vk : CK) (h : Fr) (w : RV) (hp : ProofRel zk n pf cp rp)
    (ht : TxRel zk n tp tp') (_ : DeltaRel d d') (hk : KeyRel vk h w)
    (hn : n.val = vk.log_circuit_size.val) :
    ultrahonk_core.shplemini.verify_shplemini HI l1 cp vk.log_circuit_size vk.commitments
      (withDelta tp d) genPoint ⦃ a ours =>
      reference_shplemini.verify_shplemini l2 rp w.vk (refWithDelta tp' d') ⦃ b theirs =>
        Joined cp.kzg_quotient l1 l2 a ours b theirs ∧ Frame l1 ours ∧
          Small ours (B + 1000) ⦄ ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hS
  obtain ⟨⟨-, L, -, hc, hr⟩, -⟩ := hp
  obtain ⟨D, tc, tr⟩ := ht
  obtain ⟨k, -, kc, kr, -, -⟩ := hk
  have hbig := TopTx.usize_big
  apply spec_mono (Shplemini.shplemini_of_stages l1 l2 hl (by omega) (by omega) (by omega)
    hc hr tc tr kc kr hn { tp.rel_params with public_inputs_delta := d }
    { tp'.rel_params with public_inputs_delta := d' })
  rintro ⟨a, ours⟩ h1
  apply spec_mono h1
  rintro ⟨b, theirs⟩ ⟨⟨H, h2, h3, h4, h5⟩, hf, g1, g2, g3, g4, g5⟩
  refine ⟨⟨H, h2, h3, fun hg => ?_, fun hg => ?_⟩, hf, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, s, r⟩ := h4 ((TopTx.goodHints_iff _ _ _).mp hg)
    exact ⟨c, s, same_result _ _ _ r⟩
  · exact h5 fun hg' => hg ((TopTx.goodHints_iff _ _ _).mpr hg')
  · omega
  · omega
  · rw [g4]; omega
  · omega
  · rw [g5]; omega

/-- Every stage lemma of the end-to-end proof. -/
def stages : Stages where
  KeyRel := KeyRel
  ProofRel := ProofRel
  PiOk := PiOk
  TxRel := TxRel
  DeltaRel := DeltaRel
  key_fields := key_fields
  empty_ok := empty_field
  words_ok := TopTx.words_ok
  gen_ok := Shplemini.generator_bytes_eq
  key := key_field
  parse := parse_field
  pi := pi_field
  tx := TopTx.tx
  delta := TopTx.delta
  sumcheck := sumcheck_field
  shplemini := shplemini_field
  fold := fold_field ProofRel fun _ _ _ _ _ ⟨⟨_, L, _, hc, hr⟩, _⟩ => ⟨L, hc, hr⟩

end StageRels

/-- The optimised verifier equals develop's, for every key, proof, public inputs, flavour, set of
rejected points and host answers. -/
theorem check_verify_holds : ∀ vk_bytes proof pi zk bad answers,
    verify_checks.check_verify vk_bytes proof pi zk bad answers = ok true :=
  TopOutline.check_verify_of_stages StageRels.stages
