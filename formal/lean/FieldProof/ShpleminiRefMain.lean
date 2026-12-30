import FieldProof.ShpleminiDefs
import FieldProof.TranscriptBytes
import FieldProof.ClaimsSop
import FieldProof.ParserCore
import FieldProof.TranscriptReader
import FieldProof.ShpleminiCoreOps
import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.SumcheckRef
import FieldProof.ConsistencyCoreOps
import FieldProof.SumcheckConst
import FieldProof.ShpleminiCoreInv
/-! The spec of the reference `verify_shplemini` in `src/reference_shplemini.rs`: from any
`HostLog` with room for one more call, the result is the model's `run`, and the log gains one
`G1Msm` call on success. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

abbrev HL := host_log.HostLog

end Shplemini
