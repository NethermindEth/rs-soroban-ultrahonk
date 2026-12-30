import FieldProof.SameValues
import FieldProof.ParserRefLoad
import FieldProof.SumcheckLoopCore
/-! The proof parser: the core's `load_proof` and develop's give the same result. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg RV)
open Claims (U4)
open Rel.Core (FV)

/-- `same_point` returns `true` on equal bytes. -/
theorem same_point_true (a b : Array U8 64#usize) (h : a.val = b.val) :
    host_log.same_point a b ⦃ res => res = true ⦄ :=
  spec_mono (same_point_spec a b) fun _ he => he.mpr h

/-- `Proof::empty` of the zero bytes leaves every unread entry zero or at infinity. -/
theorem empty_spec :
    ultrahonk_core.proof.Proof.empty host_log.Bytes64.Insts.CoreCloneClone
      (Array.repeat 64#usize 0#u8) ⦃ p => Empty0 p ⦄ := by
  unfold ultrahonk_core.proof.Proof.empty
  simp only [host_log.Bytes64.Insts.CoreCloneClone.clone, bind_ok]
  step with Tx.zero_array_v 8#usize as ⟨a, ha⟩
  step with Tx.zero_array_v 41#usize as ⟨a3, ha3⟩
  step with Tx.zero_array_v 25#usize as ⟨a5, ha5⟩
  refine ⟨fun i hi k hk => ?_, fun k hk => ?_, ha5⟩
  · simp only [rc]
    rw [rep_get _ _ (by simpa using hi), rep_get _ _ (by simpa using hk)]
    exact Sumcheck.Loop.plain_zero_spec
  · simp only [pk]
    rw [rep_get _ _ (by simpa using hk)]
    simp [Z64, Array.repeat]

/-- The model errors of the two parsers agree: the limbs differ only when the length is
wrong, and then both errors are `ProofLength`. -/
theorem loadErr_eq (bad : Slice (Array U8 64#usize)) (zk : Bool) (n : ℕ) (pf : List U8)
    (L L' : L8) (hL : LenOk zk n pf.length → ∀ k < 8, (lim L k).val = seg pf k 1)
    (hL' : LenOk zk n pf.length → ∀ k < 8, (lim L' k).val = seg pf k 1) :
    loadErr bad zk n pf L = loadErr bad zk n pf L' := by
  by_cases hLen : LenOk zk n pf.length
  · rw [L8_ext L L' fun k hk => (hL hLen k hk).trans (hL' hLen k hk).symm]
  · simp [loadErr, hLen]

theorem lenOk_of_none {bad : Slice (Array U8 64#usize)} {zk : Bool} {n : ℕ} {pf : List U8}
    {L : L8} (h : loadErr bad zk n pf L = none) : LenOk zk n pf.length := by
  by_contra hLen
  simp [loadErr, hLen] at h

/-- The two parsers agree: both reject, with errors of the same name, or both accept the length
and hold the values of the same words. -/
def SameLoad (zk : Bool) (n : ℕ) (pf : List U8) (r : core.result.Result Unit PE) (ours : CP)
    (r1 : core.result.Result RP reference_error.VerifyError) : Prop :=
  match r, r1 with
  | .Ok _, .Ok theirs => LenOk zk n pf.length ∧
      ∃ L : L8, (∀ k < 8, (lim L k).val = seg pf k 1) ∧ CoreOut zk n pf L ours ∧ RefOut zk n pf L theirs
  | .Err e, .Err e' => e' = ofPE e
  | _, _ => False

/-- The two parsers agree, from any two logs whose curve checks reject the same points. -/
theorem load_proof_both (h h' : host_log.HostLog) (hb : h'.bad = h.bad) (zk : Bool) (n : Usize) (pf : Slice U8)
    (ours : CP) (hE : Empty0 ours) :
    ultrahonk_core.proof.load_proof HC h zk n pf ours ⦃ r ours1 =>
      reference_proof.load_proof HR h' zk n pf ⦃ r1 => SameLoad zk n.val pf.val r ours1 r1 ⦄ ⦄ := by
  apply spec_mono (load_proof_spec h zk n pf ours hE)
  rintro ⟨r, ours1⟩ ⟨L, hL, hr⟩
  apply spec_mono (ref_load_proof_spec h' zk n pf)
  rintro r1 ⟨L', hL', hr1⟩
  rw [hb] at hr1
  have hEq := loadErr_eq h.bad zk n.val pf.val L L' hL hL'
  rcases r with _ | e <;> rcases r1 with p | e'
  · obtain ⟨hn, co⟩ := hr
    obtain ⟨hn', ro⟩ := hr1
    have hLen := lenOk_of_none hn
    have : L' = L := L8_ext L' L fun k hk => (hL' hLen k hk).trans (hL hLen k hk).symm
    subst this
    exact ⟨hLen, L', hL hLen, co, ro⟩
  · obtain ⟨hn, -⟩ := hr
    obtain ⟨q, -, hq⟩ := hr1
    rw [hEq, hq] at hn
    simp at hn
  · obtain ⟨hn', -⟩ := hr1
    simp only at hr
    rw [hEq, hn'] at hr
    simp at hr
  · obtain ⟨q, he, hq⟩ := hr1
    simp only at hr
    rw [hEq, hq] at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact he

end Parser
