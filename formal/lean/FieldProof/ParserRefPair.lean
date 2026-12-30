import FieldProof.ParserRef
import FieldProof.ParserPair
/-! Specs of the pairing-point object of the reference parser `src/reference_proof.rs`, against
the model of `ParserPair`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)
open Claims (U4)

/-- `any_nonzero limb e` is `false` exactly when the first `e` bytes are zero. -/
theorem any_nonzero_spec (limb : Array U8 32#usize) (e : Usize) (he : e.val ≤ 32) :
    reference_proof.any_nonzero limb e ⦃ b =>
      (b = false ↔ ∀ j < e.val, limb.val[j]! = 0#u8) ⦄ := by
  unfold reference_proof.any_nonzero reference_proof.any_nonzero_loop
  apply loop.spec_decr_nat (measure := fun (j : Usize) => 32 - j.val)
    (inv := fun (j : Usize) => j.val ≤ e.val ∧ ∀ k < j.val, limb.val[k]! = 0#u8)
  · rintro j ⟨hj, hz⟩
    unfold reference_proof.any_nonzero_loop.body
    split
    · step as ⟨x, hx⟩
      have hx' : x = limb.val[j.val]! := by rw [hx, getElem!_pos]
      split
      · simp only [spec_ok, Bool.true_eq_false, false_iff]
        intro h
        have := h j.val (by scalar_tac)
        rw [← hx'] at this
        simp_all
      · step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        by_cases hkj : k < j.val
        · exact hz k hkj
        · rename_i hx0
          rw [show k = j.val by omega, ← hx']
          apply UScalar.eq_of_val_eq; simpa using hx0
    · simp only [spec_ok, true_iff]
      intro k hk
      exact hz k (by scalar_tac)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- The reference `is_infinity`: the point's bytes are zero. -/
theorem ref_is_infinity_spec (p : Array U8 64#usize) :
    reference_proof.is_infinity p ⦃ b => (b = true ↔ p.val = Z64) ⦄ := by
  unfold reference_proof.is_infinity reference_proof.is_infinity_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 64 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 64 ∧ ∀ k < i.val, p.val[k]! = 0#u8)
  · rintro i ⟨hi, hz⟩
    unfold reference_proof.is_infinity_loop.body
    simp only [reference_transcript.GROUP_ELEMENT_SIZE]
    split
    · step as ⟨x, hx⟩
      have hx' : x = p.val[i.val]! := by rw [hx, getElem!_pos]
      split
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro hp
        have : x = 0#u8 := by
          rw [hx', hp, Z64, getElem!_pos _ _ (by simp; scalar_tac), List.getElem_replicate]
        simp_all
      · step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        by_cases hki : k < i.val
        · exact hz k hki
        · rename_i hx0
          rw [show k = i.val by omega, ← hx']
          apply UScalar.eq_of_val_eq; simpa using hx0
    · have : i.val = 64 := by scalar_tac
      simp only [spec_ok, true_iff, Z64]
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [← getElem!_pos]; exact hz k (by simp at hk; omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

end Parser
