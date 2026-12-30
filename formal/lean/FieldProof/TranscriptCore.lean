import FieldProof.TranscriptBytes
import FieldProof.TranscriptHostLog
import FieldProof.RelCoreOps
/-! Specs of the stages of the core's `generate_transcript` over any `Keccak` that answers from `D` (`Sim`): each round hashes
the previous challenge and the next run of proof words, as `M.step` records. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Rel.Core (FV)

/-- `Fr::zero_array` holds zeros. -/
theorem zero_array_v (N : Usize) :
    ultrahonk_core.field.Fr.zero_array N ⦃ a => ∀ j < N.val, FV (a.val[j]!) 0 ⦄ := by
  unfold ultrahonk_core.field.Fr.zero_array
  simp only [spec_ok]
  intro j hj
  simp [Array.repeat, getElem!_pos, hj, Rel.Core.zero_v]

end Tx
