import FieldProof.TopOutline
import FieldProof.ClaimsParser
import FieldProof.TranscriptBytes
import FieldProof.TranscriptHostLog
import FieldProof.RelCoreOps
import FieldProof.VkHost
import FieldProof.KeyParseStage
/-! What each stage of the whole verifier leaves for the later ones: the relations that
`TopOutline.Stages` takes as fields. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace StageRels
open TopOutline (CK RV U4 Fr)

/-- The core key and hash, and develop's reloaded verifier, hold one accepted key. -/
def KeyRel (vk : CK) (h : Fr) (w : RV) : Prop := ∃ k : List U8, Vk.KeyRel k vk h w

end StageRels
