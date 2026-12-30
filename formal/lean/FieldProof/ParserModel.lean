import FieldProof.ParserHost
/-! The model of a proof's checks that both parsers are proven against: after the pairing-point
object, a proof is a sequence of scalars and points, each checked as it is read, and a parser
returns the error of the first element that fails its check. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg)

/-- The points at words `o + 2k`, `k < n`, are not in `bad`. -/
def Pts (bad : Slice (Array U8 64#usize)) (pf : List U8) (o n : ℕ) : Prop :=
  ∀ k < n, Good bad (seg pf (o + 2 * k) 2)

section
variable {bad : Slice (Array U8 64#usize)} {pf : List U8}

end

end Parser
