import FieldProof.SameValues
import FieldProof.ParserRefLoad
import FieldProof.ClaimsBase
import FieldProof.SumcheckDefs
import FieldProof.SumcheckRef
import FieldProof.SumcheckConst
import FieldProof.SumcheckCore
/-! The proof parser: the core's `load_proof` and develop's give the same result. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg)
open Claims (U4)
open Rel.Core (FV)

/-- `same_point` returns `true` on equal bytes. -/
theorem same_point_true (a b : Array U8 64#usize) (h : a.val = b.val) :
    host_log.same_point a b ⦃ res => res = true ⦄ :=
  spec_mono (same_point_spec a b) fun _ he => he.mpr h

end Parser
