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

/-- The barycentric denominator of point `k` over the points `0..N`: the product of `k - j`
over every other point `j`. -/
def bary (N k : ℕ) : F := ∏ j ∈ (Finset.range N).erase k, ((k : F) - j)

/-- develop `compute_next_target_sum` over the points `0..N`: `none` when a scaled denominator
`bary N k * (u - k)` is zero, where the batch inversion fails; otherwise
`B(u) * sum (y k / (bary N k * (u - k)))` with `B(u)` the product of every `u - k`. -/
def naiveNext (N : ℕ) (y : ℕ → F) (u : F) : Option F :=
  if ∃ k < N, bary N k * (u - k) = 0 then none
  else some ((∏ k ∈ Finset.range N, (u - k)) *
    ∑ k ∈ Finset.range N, y k * (bary N k * (u - k))⁻¹)

/-- `pair_7`: `y[7 - p] (u - p) + y[p] (7 - p - u)`. -/
def pair7 (y : ℕ → F) (u : F) (p : ℕ) : F := y (7 - p) * (u - p) + y p * ((7 - p : ℕ) - u)

/-- `ultrahonk_core::sumcheck::next_target_sum`, step by step, in the field. -/
def optNext8 (y : ℕ → F) (u : F) : Option F :=
  let v := u * (u - 7)
  let q1 := v + 6
  let q2 := v + 10
  let q3 := v + 12
  let q01 := v * q1
  let q23 := q2 * q3
  if q01 = 0 ∨ q23 = 0 then none
  else
    let s01 := 1 * pair7 y u 0 * q1 + (-7) * pair7 y u 1 * v
    let s23 := 3 * pair7 y u 2 * q3 + (-5) * pair7 y u 3 * q2
    some ((1 * s01 * q23 + 7 * s23 * q01) * (5040 : F)⁻¹)

/-- `pair_8`: `y[4 + j] (w + j) + y[4 - j] (w - j)`. -/
def pair8 (y : ℕ → F) (w : F) (j : ℕ) : F := y (4 + j) * (w + j) + y (4 - j) * (w - j)

/-- `ultrahonk_core::sumcheck::next_target_sum_zk`, step by step, in the field. -/
def optNext9 (y : ℕ → F) (u : F) : Option F :=
  let w := u - 4
  let v := w * w
  let q1 := v + (-1)
  let q2 := v + (-4)
  let q3 := v + (-9)
  let q4 := v + (-16)
  let q12 := q1 * q2
  let q34 := q3 * q4
  let all := q12 * q34
  if w = 0 ∨ all = 0 then none
  else
    let s12 := (-2) * pair8 y w 1 * q2 + 1 * pair8 y w 2 * q1
    let s34 := (-8) * pair8 y w 3 * q4 + 1 * pair8 y w 4 * q3
    let odd := 28 * s12 * q34 + 1 * s34 * q12
    let centre := y 4 + y 4
    some ((1 * odd * w + 35 * centre * all) * (40320 : F)⁻¹)

/-- `partially_evaluate_pow`: `pow * (1 + u * (gate - 1))`. -/
def powNext (gate pow u : F) : F := pow * (1 + u * (gate - 1))

/-! What the constants of `ultrahonk_core::sumcheck` hold. `SumcheckConst.lean` proves each. -/

/-- `POINTS[i]` holds `i`. -/
def PointsSpec : Prop :=
  ultrahonk_core.sumcheck.POINTS ⦃ a => ∀ i < 9, Valid (a.val[i]!) ∧ fv (a.val[i]!) = i ⦄

/-- `PAIR_OFFSETS` holds `6, 10, 12`. -/
def PairOffsetsSpec : Prop :=
  ultrahonk_core.sumcheck.PAIR_OFFSETS ⦃ a =>
    ∀ i < 3, Valid (a.val[i]!) ∧ fv (a.val[i]!) = ((i + 1) * (6 - i) : ℕ) ⦄

/-- `MINUS_SQUARES` holds `-1, -4, -9, -16`. -/
def MinusSquaresSpec : Prop :=
  ultrahonk_core.sumcheck.MINUS_SQUARES ⦃ a =>
    ∀ j < 4, Valid (a.val[j]!) ∧ fv (a.val[j]!) = -(((j + 1) ^ 2 : ℕ) : F) ⦄

/-- `INV_FACTORIAL_7` holds `1 / 7!`. -/
def InvFactorial7Spec : Prop :=
  ultrahonk_core.sumcheck.INV_FACTORIAL_7 ⦃ c => Valid c ∧ fv c = (5040 : F)⁻¹ ⦄

/-- `INV_FACTORIAL_8` holds `1 / 8!`. -/
def InvFactorial8Spec : Prop :=
  ultrahonk_core.sumcheck.INV_FACTORIAL_8 ⦃ c => Valid c ∧ fv c = (40320 : F)⁻¹ ⦄

end Sumcheck
