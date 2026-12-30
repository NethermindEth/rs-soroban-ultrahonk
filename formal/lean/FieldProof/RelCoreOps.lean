import FieldProof.RelCoreBase
/-! Field specs of the helpers of `ultrahonk_core::relations`: entity and alpha reads, `Fr::dot`,
the `Element` defaults on `Fr`, and the constants. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel.Core
open Sumcheck Sumcheck.Round

/-- The position of a wire in bb's entity order. `index_v` shows it is the discriminant. -/
def widx : ultrahonk_core.types.Wire → ℕ
  | .Sigma1 => 0
  | .Sigma2 => 1
  | .Sigma3 => 2
  | .Sigma4 => 3
  | .Id1 => 4
  | .Id2 => 5
  | .Id3 => 6
  | .Id4 => 7
  | .LagrangeFirst => 8
  | .LagrangeLast => 9
  | .QLookup => 10
  | .Table1 => 11
  | .Table2 => 12
  | .Table3 => 13
  | .Table4 => 14
  | .Qm => 15
  | .Qr => 16
  | .Qo => 17
  | .Qc => 18
  | .Ql => 19
  | .Q4 => 20
  | .QArith => 21
  | .QRange => 22
  | .QElliptic => 23
  | .QMemory => 24
  | .QNnf => 25
  | .QPoseidon2External => 26
  | .QPoseidon2Internal => 27
  | .Wl => 28
  | .Wr => 29
  | .Wo => 30
  | .W4 => 31
  | .ZPerm => 32
  | .LookupInverses => 33
  | .LookupReadCounts => 34
  | .LookupReadTags => 35
  | .WlShift => 36
  | .WrShift => 37
  | .WoShift => 38
  | .W4Shift => 39
  | .ZPermShift => 40

theorem index_v (w : ultrahonk_core.types.Wire) :
    ultrahonk_core.types.Wire.index w ⦃ i => i.val = widx w ∧ widx w < 41 ⦄ := by
  unfold ultrahonk_core.types.Wire.index
  rcases System.Platform.numBits_eq with h | h <;>
  cases w <;> simp [widx, ultrahonk_core.types.Wire.read_discriminant, h]

/-- An in-bounds read of an array. -/
theorem index_ok' {α : Type} [Inhabited α] {n : Usize} (p : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize p i = ok (p.val[i.val]!) := by
  have hl : i.val < p.val.length := by simpa using h
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    getElem!_pos p.val i.val hl]

/-! `Fr::dot`. -/

/-! The `Element` defaults on `Fr`. -/

/-- `Fr::ZERO` holds `0`. -/
theorem zero_v : FV ultrahonk_core.field.Fr.ZERO 0 := by
  unfold ultrahonk_core.field.Fr.ZERO
  refine ⟨valid_ZERO.1, ?_⟩
  unfold fv; rw [valid_ZERO.2]; simp

/-! The constants of `ultrahonk_core::relations`. -/

end Rel.Core
