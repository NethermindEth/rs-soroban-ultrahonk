import FieldProof.TopCheck
import FieldProof.StageFields
/-! The claim of `src/verify_checks.rs`: the optimised verifier equals develop's, for every input.
`stages` holds the lemma of every stage, and `check_verify_of_stages` joins them. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace StageRels
open TopOutline

/-- Every stage lemma of the end-to-end proof. -/
def stages : Stages where
  KeyRel := KeyRel
  key_fields := key_fields
  key := key_field

end StageRels

/-- The optimised verifier equals develop's, for every key, proof, public inputs, flavour, set of
rejected points and host answers. -/
theorem check_verify_holds : ∀ vk_bytes proof pi zk bad answers,
    verify_checks.check_verify vk_bytes proof pi zk bad answers = ok true :=
  TopOutline.check_verify_of_stages StageRels.stages
