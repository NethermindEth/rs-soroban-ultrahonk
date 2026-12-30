import FieldProof.ParserRefPair
/-! Specs of the stages of the reference `load_proof` in `src/reference_proof.rs` with `HostLog`,
against the same model as the core's in `ParserCoreLoad`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)
open Claims (U4)

/-- Entry `k` of a repeated array. -/
theorem rep_get {α : Type} [Inhabited α] {N : Usize} (v : α) (k : ℕ) (hk : k < N.val) :
    (Array.repeat N v).val[k]! = v := by
  unfold Array.repeat
  rw [getElem!_pos _ _ (by simp; omega)]
  simp

end Parser
