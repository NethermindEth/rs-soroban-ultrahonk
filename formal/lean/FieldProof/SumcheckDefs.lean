import FieldProof.Prime
/-! Field meaning of the values in the sumcheck proofs, and the two round formulas: develop's
barycentric formula with inverses (`naiveNext`) and the inversion-free closed forms of
`ultrahonk_core::sumcheck` (`optNext8`, `optNext9`). -/
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck

/-- The scalar field. A field by `fact_r_prime`. -/
abbrev F := ZMod r

/-- A default library integer, so that arrays of them can be indexed with `[k]!`. -/
instance : Inhabited (crypto_bigint.uint.Uint 4#usize) := ⟨⟨Array.repeat 4#usize (0#u64 : U64)⟩⟩

/-- The Montgomery radix `2^261` as a field element. -/
def Rm : F := 2 ^ 261

/-- The field element that an `Fr` holds: its value is the element times `2^261`. -/
def fv (a : Array U32 9#usize) : F := (value a : F) * Rm⁻¹

/-- The field element that a `Plain` holds: its value. -/
def pv (a : Array U32 9#usize) : F := (value a : F)

/-! What the constants of `ultrahonk_core::sumcheck` hold. `SumcheckConst.lean` proves each. -/

end Sumcheck
