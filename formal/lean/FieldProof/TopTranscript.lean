import FieldProof.TopOutline
import FieldProof.StageRels
import FieldProof.PublicInputsCheck
import FieldProof.PublicInputsCore
import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.SumcheckRef
import FieldProof.RelCoreOps
import FieldProof.SumcheckLoopCore
import FieldProof.ClaimsBase
import FieldProof.ConsistencyCoreOps
import FieldProof.SumcheckConst
import FieldProof.TranscriptBytes
import FieldProof.ParserCore
import FieldProof.TranscriptReader
import FieldProof.TranscriptCoreSum
import FieldProof.TranscriptHostLog
import FieldProof.TranscriptRefDefs
import FieldProof.TranscriptCore
import FieldProof.TranscriptParsed
/-! The transcript and public-input delta stages in the shape of the `tx` and `delta` fields of
`TopOutline.Stages`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace TopTx

open TopOutline (HL HI KI PI CC SameLog Small Frame)
open StageRels (KeyRel ProofRel PiOk)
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

/-! ### The stages -/

end TopTx
