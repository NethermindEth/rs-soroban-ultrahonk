import FieldProof.TranscriptCore
/-! Spec of the core's sumcheck rounds over any `Keccak` that answers from `D` (`Sim`): round `i` hashes the previous
challenge and univariate `i`, as `sumM` records. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Rel.Core (FV)

/-- Proof words of the flavour and `n`: the model rounds and the KZG quotient. -/
def pwords (zk : Bool) (n : ℕ) : ℕ := h0 zk n + 4

end Tx
