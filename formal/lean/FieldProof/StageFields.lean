import FieldProof.StageRels
import FieldProof.TopTranscript
/-! The `key`, `parse` and `pi` fields of `TopOutline.Stages`, and its small facts, at the
relations of `StageRels`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace StageRels
open TopOutline

/-- Key load, store and reload. -/
theorem key_field : ∀ (l1 l2 : HL), SameLog l1 l2 → Small l1 0 → ∀ (pf : Slice U8),
    verify_checks.stored_key l1 pf ⦃ a ours =>
      refKey l2 pf ⦃ b theirs => SameLog ours theirs ∧ ours.hints = l1.hints ∧
        theirs.hints = l2.hints ∧ Frame l1 ours ∧ Small ours 1 ∧
        match a, b with
        | .Ok (vk, h), .Ok w => StageRels.KeyRel vk h w
        | .Err e, .Err e' => vkName e = e'
        | _, _ => False ⦄ ⦄ := by
  intro l1 l2 hl hs pf
  obtain ⟨s1, s2, s3, s4, s5⟩ := hs
  apply spec_mono (Vk.key_round_trip_stage l1 l2 hl pf (by scalar_tac) (by scalar_tac))
  rintro ⟨a, ours⟩ h
  apply spec_mono h
  rintro ⟨b, theirs⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, ?_⟩
  rcases a with ⟨vk, h⟩ | e <;> rcases b with v | e'
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, v, hv, hc⟩, hk⟩ := h4
    refine ⟨⟨a1, a2, a3⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, _, hk⟩ <;> simp_all
  · exact h4.elim
  · exact h4.elim
  · obtain ⟨rfl, he⟩ := h4
    refine ⟨⟨rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | omega | (subst he; cases e' <;> rfl)

/-- The key fields that `verify` reads directly. -/
theorem key_fields (vk : CK) (h : Fr) (w : RV) (hk : KeyRel vk h w) :
    vk.log_circuit_size = w.vk.log_circuit_size ∧ 1 ≤ vk.log_circuit_size.val ∧
      vk.log_circuit_size.val ≤ 25 ∧ vk.num_public_inputs = w.vk.num_public_inputs ∧
      vk.pub_inputs_offset = w.vk.pub_inputs_offset := by
  obtain ⟨k, hk⟩ := hk
  exact hk.fields

end StageRels
