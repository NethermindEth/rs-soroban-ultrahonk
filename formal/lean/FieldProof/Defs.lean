import FieldProof.Extraction.Funs
/-! Numbers held by the Rust types. The kernel proofs and the library proofs share these. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

/-- The BN254 scalar modulus. -/
def r : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- Limb `j` as a number. -/
def limb (a : Array U32 9#usize) (j : ℕ) : ℕ := (a.val[j]!).val
/-- Value of the first `n` limbs, base `2^29`. -/
def valN (a : Array U32 9#usize) (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, limb a j * 2^(29*j)
/-- The number that nine limbs hold. -/
def value (a : Array U32 9#usize) : ℕ := valN a 9
/-- Every limb is below `2^29`. -/
def Limbs29 (a : Array U32 9#usize) : Prop := ∀ j < 9, limb a j < 2^29
/-- A kernel operand: normalised limbs, value below `2r`. -/
def Valid (a : Array U32 9#usize) : Prop := Limbs29 a ∧ value a < 2 * r

/-- Word `j` of a library integer. -/
def word (x : crypto_bigint.uint.Uint 4#usize) (j : ℕ) : ℕ := (x.limbs.val[j]!).val
/-- The number that a library integer holds. -/
def u256 (x : crypto_bigint.uint.Uint 4#usize) : ℕ := ∑ j ∈ Finset.range 4, word x j * 2^(64*j)
