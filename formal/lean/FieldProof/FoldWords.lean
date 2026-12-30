import FieldProof.SumcheckConst
import FieldProof.TranscriptBytes
import FieldProof.PublicInputsCore
import FieldProof.RelCoreBase
import FieldProof.SumcheckLoopCore
import FieldProof.ClaimsBase
import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.Extraction.Funs
import FieldProof.ConsistencyCoreOps
/-! The scalar both folds send to the host: the 64-bit words of a digest reduced modulo `r`.
The core reads it with `Fr::from_array`, `to_plain` and `Plain::to_words`; develop's reference
with `decode` and crypto-bigint's `to_words`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

open Sumcheck (F fv pv)
open Rel.Core (FV)

/-- The number that four little-endian 64-bit words hold. -/
def wsum (w : Array U64 4#usize) : ℕ := ∑ i ∈ Finset.range 4, (w.val[i]!).val * 2^(64*i)

/-- `Plain::to_words` of a reduced value: the words of its canonical value. -/
theorem plain_to_words_spec (c : Array U32 9#usize) (hc : Valid c) :
    ultrahonk_core.field.Plain.to_words c ⦃ w => wsum w = value c % r ⦄ := by
  unfold ultrahonk_core.field.Plain.to_words
  step with canonical_spec c hc as ⟨d, hd, hdv⟩
  have hr : r < 2^256 := by unfold r; norm_num
  have hr0 : 0 < r := by unfold r; norm_num
  have : value d < 2^256 := by rw [hdv]; have := Nat.mod_lt (value c) hr0; omega
  apply spec_mono (to_words_spec d hd this)
  intro w hw
  rw [wsum, hw, hdv]

end Fold
