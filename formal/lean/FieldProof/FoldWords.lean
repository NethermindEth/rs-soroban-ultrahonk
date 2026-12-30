import FieldProof.FoldHost
import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
import FieldProof.SumcheckConst
import FieldProof.ClaimsConsistency
import FieldProof.PublicInputsCore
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

/-- Four words are fixed by their number. -/
theorem words_ext (w w' : Array U64 4#usize) (h : wsum w = wsum w') : w = w' := by
  simp only [wsum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have b : ∀ (v : Array U64 4#usize) (i : ℕ), (v.val[i]!).val < 2^64 := fun v i => by
    have := (v.val[i]!).hBounds; simpa using this
  have b0 := b w 0; have b1 := b w 1; have b2 := b w 2; have b3 := b w 3
  have c0 := b w' 0; have c1 := b w' 1; have c2 := b w' 2; have c3 := b w' 3
  have e : ∀ i < 4, (w.val[i]!).val = (w'.val[i]!).val := by
    intro i hi
    interval_cases i <;> omega
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < 4 := by simpa using h1
  rw [← getElem!_pos, ← getElem!_pos]
  exact UScalar.eq_of_val_eq (e k hk)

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

/-- crypto-bigint's `to_words`: the words of the number. -/
theorem host_words_spec (z : Claims.U4) :
    host_log.words z ⦃ w => wsum w = u256 z ⦄ := by
  unfold host_log.words
  apply spec_mono (Tx.uint_to_words_spec z)
  intro w hw
  rw [wsum]
  unfold u256
  apply Finset.sum_congr rfl
  intro i hi
  rw [hw i (by simpa using hi)]

end Fold
