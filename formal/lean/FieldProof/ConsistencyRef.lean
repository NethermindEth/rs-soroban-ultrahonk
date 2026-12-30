import FieldProof.ConsistencyAlgebra
import FieldProof.SumcheckRef
/-! Specs of the reference consistency check in `src/reference_consistency.rs`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency

open Claims (U4)
open Sumcheck (F mul_mod_F add_mod_F sub_mod_F)

/-- `is_zero` of a number below `r` tests the field element. -/
theorem is_zero_F (x : U4) (hx : u256 x < r) :
    reference_sumcheck.is_zero x ⦃ b => (b = true ↔ (u256 x : F) = 0) ⦄ := by
  unfold reference_sumcheck.is_zero
  step with Claims.zero_spec as ⟨z, hz⟩
  apply spec_mono (Library.same_spec x z)
  intro b hb
  rw [hb, hz, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h; rw [h]; exact dvd_zero _
  · intro h; exact Nat.eq_zero_of_dvd_of_lt h hx

/-- `pow_subgroup_size` is the 256th power. -/
theorem pow_256_spec (x : U4) :
    reference_consistency.pow_subgroup_size x ⦃ p => u256 p < r ∧ (u256 p : F) = (u256 x : F) ^ 256 ⦄ := by
  unfold reference_consistency.pow_subgroup_size reference_consistency.pow_subgroup_size_loop
  apply loop.spec_decr_nat (measure := fun s => (8 - s.2.val).toNat)
    (inv := fun s => 0 ≤ s.2.val ∧ s.2.val ≤ 8 ∧ (s.2.val = 0 ∨ u256 s.1 < r) ∧
      (u256 s.1 : F) = (u256 x : F) ^ (2 ^ s.2.val.toNat))
  · rintro ⟨p, s⟩ ⟨h0, h8, hlt, hp⟩
    unfold reference_consistency.pow_subgroup_size_loop.body
    dsimp only at h0 h8 hlt hp ⊢
    split
    · step with mul_mod_F p p as ⟨p1, hp1, hp1'⟩
      step as ⟨s1, hs1⟩
      refine ⟨by omega, by scalar_tac, Or.inr hp1, ?_, by scalar_tac⟩
      rw [hp1', hp, ← pow_add, hs1]
      have : (s.val + 1).toNat = s.val.toNat + 1 := by omega
      rw [this, pow_succ]; ring_nf
    · have : s.val = 8 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hlt hp
      exact ⟨by omega, by simpa using hp⟩
  · simp

/-- The third loop is the sum of the products, for entries below `r`. -/
theorem dot_spec (a b : Array U4 256#usize) (z : U4) (hz : u256 z = 0) :
    reference_consistency.evals_consistency_loop2 a b z 0#usize ⦃ s => u256 s < r ∧ (u256 s : F) =
      ∑ i ∈ Finset.range 256, (u256 (a.val[i]!) : F) * u256 (b.val[i]!) ⦄ := by
  unfold reference_consistency.evals_consistency_loop2
  apply loop.spec_decr_nat (measure := fun s => 256 - s.2.val)
    (inv := fun s => s.2.val ≤ 256 ∧ u256 s.1 < r ∧ (u256 s.1 : F) =
      ∑ i ∈ Finset.range s.2.val, (u256 (a.val[i]!) : F) * u256 (b.val[i]!))
  · rintro ⟨sum, i⟩ ⟨hi, hs, hs'⟩
    unfold reference_consistency.evals_consistency_loop2.body
    simp only [reference_consistency.SUBGROUP_SIZE]
    dsimp only at hi hs hs' ⊢
    split
    · have hi256 : i.val < 256 := by scalar_tac
      step as ⟨x, hxe⟩
      step as ⟨y, hye⟩
      step with mul_mod_F x y as ⟨m, hm, hm'⟩
      step with add_mod_F sum m hs hm as ⟨s1, hs1, hs1'⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, hs1, ?_, by omega⟩
      rw [hs1', hm', hs', hi1, Finset.sum_range_succ, hxe, hye,
        getElem!_pos a.val i.val (by scalar_tac), getElem!_pos b.val i.val (by scalar_tac)]
    · have : i.val = 256 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hs'
      exact ⟨hs, hs'⟩
  · refine ⟨by simp, by rw [hz]; unfold r; norm_num, by rw [hz]; simp⟩

end Consistency
