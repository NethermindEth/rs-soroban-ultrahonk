import FieldProof.TopOutline
import FieldProof.ClaimsParser
import FieldProof.TranscriptCoreSum
import FieldProof.TranscriptParsed
import FieldProof.KeyParseStage
import FieldProof.PublicInputsCheck
/-! What each stage of the whole verifier leaves for the later ones: the relations that
`TopOutline.Stages` takes as fields. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace StageRels
open TopOutline (CP RP CT RT CK RV U4 Fr)

/-- The core key and hash, and develop's reloaded verifier, hold one accepted key. -/
def KeyRel (vk : CK) (h : Fr) (w : RV) : Prop := ∃ k : List U8, Vk.KeyRel k vk h w

/-- Both parsers accepted `pf` and hold the values of the same words, and develop's proof is the
decoding of `pf` that the transcript reads: its scalars encode back to the bytes of `pf`. -/
def ProofRel (zk : Bool) (n : Usize) (pf : Slice U8) (cp : CP) (rp : RP) : Prop :=
  Parser.SameLoad zk n.val pf.val (.Ok ()) cp (.Ok rp) ∧ Tx.PP zk n.val pf.val rp

/-- Both transcripts hold the challenges of one list of digests. -/
def TxRel (zk : Bool) (n : Usize) (tp : CT) (tp' : RT) : Prop :=
  ∃ D : Slice (Array U8 32#usize), Tx.CoreT D zk n.val tp ∧ Tx.RefT D zk n.val tp'

/-- Both deltas hold one field element: the core's is a kernel operand, develop's is below `r`. -/
def DeltaRel (d : Fr) (d' : U4) : Prop :=
  ∃ x : Sumcheck.F, Rel.Core.FV d x ∧ Tx.RV d' x

/-- The public inputs are as many as the key says, each below `r`. -/
def PiOk (pi : Slice U8) (n : U64) : Prop :=
  PublicInputs.LenOk pi.val n.val ∧ Parser.Canon pi.val 0 (pi.val.length / 32)

/-- The limbs of the pairing-point object, as the pairing fold reads them. -/
theorem ProofRel.limbs {zk : Bool} {n : Usize} {pf : Slice U8} {cp : CP} {rp : RP}
    (h : ProofRel zk n pf cp rp) (k : ℕ) (hk : k < 8) :
    DeltaRel (cp.pairing_point_object.val[k]!) (rp.pairing_point_object.val[k]!) := by
  obtain ⟨⟨-, L, -, ⟨_, -, hc, -⟩, ⟨_, -, hr, -⟩⟩, -⟩ := h
  exact ⟨_, hc k hk, hr k hk⟩

end StageRels
