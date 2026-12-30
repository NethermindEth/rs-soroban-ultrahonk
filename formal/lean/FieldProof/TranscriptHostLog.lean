import FieldProof.TranscriptDefs
/-! Specs of `HostLog` as the transcript's `Keccak`: a hash appends a Keccak call
with its input to the log and returns the next digest. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {L0 : host_log.HostLog}

/-- `extend_from_slice` appends the bytes of `x`. -/
theorem extend_spec (v : alloc.vec.Vec U8) (x : Slice U8) (h : v.val.length + x.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v x ⦃ v' => v'.val = v.val ++ x.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply spec_bind (List.clone_spec (fun _ _ => rfl))
  intro l hl
  simp [hl.1]

end Tx
