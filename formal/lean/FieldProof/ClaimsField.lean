import FieldProof.ClaimsBase
import FieldProof.FoldWords
import FieldProof.Library
import FieldProof.LibraryBits
import FieldProof.PublicInputsCore
import FieldProof.RelCoreBase
import FieldProof.ShpleminiCoreOps
import FieldProof.TranscriptBytes
/-! The claim of `src/field_checks.rs`: our field multiplication equals crypto-bigint's. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

/-- Our product of any two 32-byte numbers, each read modulo r, is their product modulo r. -/
theorem check_mul_holds : ∀ a b, field_checks.check_mul a b = ok true := by
  intro a b
  suffices h : field_checks.check_mul a b ⦃ res => res = true ⦄ by
    cases e : field_checks.check_mul a b <;> rw [e] at h <;> simp_all
  unfold field_checks.check_mul
  step with PublicInputs.from_array_v a as ⟨f, hf⟩
  step with PublicInputs.from_array_v b as ⟨f1, hf1⟩
  step with Rel.Core.mul_ff_oo f f1 _ _ hf hf1 as ⟨o, ho⟩
  step with Tx.decode_spec a as ⟨u, hu⟩
  step with Tx.decode_spec b as ⟨u1, hu1⟩
  step with Library.mul_mod_spec u u1 as ⟨e, he⟩
  step with Shplemini.Core.to_plain_v o _ ho as ⟨p, hp⟩
  step with Fold.plain_to_words_spec p hp.1 as ⟨w, hw⟩
  step with Library.from_words_spec w as ⟨z, hz⟩
  apply spec_mono (Library.same_spec z e)
  intro res hres
  rw [hres, Claims.u256_of_words z w hz, he, hu, hu1]
  have h1 : ∑ i ∈ Finset.range 4, (w.val[i]!).val * 2^(64*i) = value p % r := hw
  rw [h1]
  have h2 := hp.2
  unfold Sumcheck.pv at h2
  refine (ZMod.natCast_eq_natCast_iff' _ _ r).mp ?_
  rw [h2]
  push_cast [ZMod.natCast_mod]
  rfl
