import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
import FieldProof.ClaimsSumcheck
import FieldProof.RelRef
import FieldProof.RelCore
/-! The field values of the relation parameters, on top of both relation evaluations. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel
open Sumcheck Sumcheck.Round Rel.Core
open Claims (U4)

/-- The field values of the core relation parameters. -/
def paramsOf (q : ultrahonk_core.types.RelationParameters) : Params :=
  ⟨fv q.eta, fv q.rom_logup_gamma, fv q.beta, fv q.gamma, fv q.public_inputs_delta⟩

end Rel
