import FieldProof.TopOutline
import FieldProof.StageRels
import FieldProof.VkHost
import FieldProof.PublicInputsCore
import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.SumcheckRef
import FieldProof.RelCoreOps
import FieldProof.ClaimsBase
import FieldProof.SumcheckConst
import FieldProof.SumcheckCore
import FieldProof.ConsistencyCoreOps
import FieldProof.TranscriptBytes
import FieldProof.ParserCore
import FieldProof.TranscriptReader
import FieldProof.TranscriptHostLog
/-! The transcript and public-input delta stages in the shape of the `tx` and `delta` fields of
`TopOutline.Stages`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace TopTx

open TopOutline (HL HI KI PI CC SameLog Small Frame)
open StageRels (KeyRel)
open Rel.Core (FV)
open Sumcheck (F)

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

/-! ### The stages -/

end TopTx
