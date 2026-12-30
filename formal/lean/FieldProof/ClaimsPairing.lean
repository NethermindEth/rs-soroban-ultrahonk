import FieldProof.FoldCore
import FieldProof.FoldRef
import FieldProof.Negate
/-! The pairing fold stage: the core's fold and develop's, from two logs. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

open Parser (PE)
open Sumcheck (F fv)
open Claims (U4)

/-- A log with at most `B ≤ 10000` calls and answers used has room for six more calls. -/
theorem room_of_small (l : HL) {B : ℕ} (hB : B ≤ 10000) (h1 : l.calls.val.length ≤ B)
    (h2 : l.digests_used.val ≤ B) (h3 : l.points_used.val ≤ B) (h4 : l.pairings_used.val ≤ B) :
    Room l 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac

/-- Develop's result for a core result: a failing check is `ShpleminiFailed`, and an error is the
variant of the same name. -/
def devOut : core.result.Result Bool PE → core.result.Result Unit reference_error.VerifyError
  | .Ok true => .Ok ()
  | .Ok false => .Err .ShpleminiFailed
  | .Err e => .Err (refErr e)

theorem devOut_eq (a : core.result.Result Bool PE)
    (b : core.result.Result Unit reference_error.VerifyError) (h : refOut b = some (coreOut a)) :
    b = devOut a := by
  rcases a with (_ | _) | e <;> rcases b with u | ve
  · simp [refOut, coreOut] at h
  · cases ve <;> simp_all [refOut, coreOut, devOut]
  · rfl
  · cases ve <;> simp_all [refOut, coreOut]
  · simp [refOut, coreOut] at h
  · cases ve <;> simp only [refOut, coreOut, Option.some.injEq, Except.error.injEq,
      reduceCtorEq] at h <;> subst h <;> rfl

/-- The fold stage, from two logs that differ at most in their hints and have room for six
calls. The core's fold from `l1` and develop's from `l2` append the same calls, still differ at
most in their hints, request no hint, and return the same result. -/
theorem fold_stage (l1 l2 : HL) (hl : Vk.SameLog l1 l2) (obj : Array Sumcheck.Round.A9 8#usize)
    (hv : ∀ k < 8, Valid (obj.val[k]!)) (vals : Array U4 8#usize)
    (hvals : ∀ k < 8, u256 (vals.val[k]!) < r ∧ (u256 (vals.val[k]!) : F) = fv (obj.val[k]!))
    (p0 p1 : Array U8 64#usize) (hr : Room l1 6) :
    ultrahonk_core.pairing.fold_and_check_pairing HI l1 obj p0 p1 ⦃ a ours =>
      reference_pairing.fold_and_check_pairing l2 vals p0 p1 ⦃ b theirs =>
        Vk.SameLog ours theirs ∧ ours.hints = l1.hints ∧ theirs.hints = l2.hints ∧
        (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
        b = devOut a ∧ refOut b = some (coreOut a) ⦄ ⦄ := by
  have hval : ∀ k < 8, u256 (vals.val[k]!) = (fv (obj.val[k]!)).val := fun k hk => by
    rw [← (hvals k hk).2, ZMod.val_natCast_of_lt (hvals k hk).1]
  have eL : (LW fun k => u256 (vals.val[k]!)) = LW fun k => (fv (obj.val[k]!)).val :=
    lw_congr hval
  have eD : (∀ k < 8, (u256 (vals.val[k]!) : F) = 0) = (∀ k < 8, fv (obj.val[k]!) = 0) :=
    propext ⟨fun h k hk => (hvals k hk).2 ▸ h k hk, fun h k hk => (hvals k hk).2 ▸ h k hk⟩
  have hr2 : Room l2 6 := by unfold Vk.SameLog at hl; rw [hl]; exact hr
  apply spec_mono (core_fold_spec l1 obj hv p0 p1 hr)
  rintro ⟨a, ours⟩ hA
  apply spec_mono (ref_fold_spec l2 vals (fun k hk => (hvals k hk).1) p0 p1 hr2)
  rintro ⟨b, theirs⟩ ⟨o, hob, hB⟩
  rw [eL, eD] at hB
  obtain ⟨ho, C, x, y, z, s1, s2⟩ := foldPost_unique hl hA hB
  exact ⟨step_same hl s1 s2, s1.2.2.2.2.2.1, s2.2.2.2.2.2.1, ⟨C, s1.2.2.2.1, s2.2.2.2.1⟩,
    devOut_eq a b (by rw [hob, ho]), by rw [hob, ho]⟩

end Fold
