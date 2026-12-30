import FieldProof.PublicInputsCore
/-! Byte encodings in the transcript proof: the core's `Fr::to_bytes` and develop's `encode`
both give `be32` of the canonical value; develop's `be_number` and `decode` read 32 big-endian
bytes. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv Rm)
open Rel.Core (FV)
open Claims (U4)

/-- `be_number w` is the big-endian number of `w`. -/
theorem be_number_spec (w : Array U8 32#usize) :
    reference_transcript.be_number w ⦃ n => u256 n = Consistency.Core.beNum w ⦄ :=
  PublicInputs.be_number_spec w

/-- `decode w` is the big-endian number of `w` modulo `r`. -/
theorem decode_spec (w : Array U8 32#usize) :
    reference_transcript.decode w ⦃ z => u256 z = Consistency.Core.beNum w % r ⦄ := by
  unfold reference_transcript.decode
  apply spec_bind (be_number_spec w)
  intro n hn
  apply spec_mono (Library.reduce_spec n)
  intro u hu
  rw [hu, hn]

end Tx
