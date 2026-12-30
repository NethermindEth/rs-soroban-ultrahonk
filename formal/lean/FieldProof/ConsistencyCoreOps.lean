import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.SumcheckCore
import FieldProof.SumcheckConst
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
/-! The `Fr` operations and constants that `ultrahonk_core::consistency` uses, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency.Core

open Sumcheck (F fv pv Rm)
open Sumcheck.Round

/-- `Fr::ZERO` is reduced and holds zero. -/
theorem zero_o : Valid ultrahonk_core.field.Fr.ZERO ∧ fv ultrahonk_core.field.Fr.ZERO = 0 := by
  unfold ultrahonk_core.field.Fr.ZERO
  obtain ⟨hv, h0⟩ := Sumcheck.valid_ZERO
  refine ⟨hv, ?_⟩
  unfold fv; rw [h0]; simp

/-- The big-endian number of 32 bytes. -/
def beNum (b : Array U8 32#usize) : ℕ :=
  Sumcheck.beWord b 0 + Sumcheck.beWord b 1 * 2^64 + Sumcheck.beWord b 2 * 2^128
    + Sumcheck.beWord b 3 * 2^192

end Consistency.Core
