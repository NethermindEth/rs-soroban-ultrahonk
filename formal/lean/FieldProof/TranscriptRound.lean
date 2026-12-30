import FieldProof.TranscriptBytes
import FieldProof.TranscriptHostLog
/-! Specs of develop's `Round` in `src/reference_transcript.rs`: a round holds the bytes it
was given, in order, and `challenge` hashes them through a `Keccak`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Claims (U4)

/-- The round `r` holds the bytes `c`. -/
def RR (r : reference_transcript.Round) (c : List U8) : Prop :=
  r.len.val = c.length ∧ r.bytes.val.take r.len.val = c

theorem take_set_succ {α : Type} (l : List α) (k : ℕ) (x : α) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_take, List.length_set] at h1
  by_cases hi : i < k
  · rw [List.getElem_append_left (by simp; omega)]
    simp [Nat.ne_of_gt hi]
  · have : i = k := by omega
    subst this
    simp

/-- The bytes loop of `Round::fr` writes `bytes` after the content. -/
theorem fr_loop_spec (r : reference_transcript.Round) (c : List U8) (hr : RR r c)
    (hc : c.length + 32 ≤ 1568) (b : Array U8 32#usize) :
    reference_transcript.Round.fr_loop r b 0#usize ⦃ r' =>
      r'.len = r.len ∧ r'.bytes.val.take (r.len.val + 32) = c ++ b.val ⦄ := by
  unfold reference_transcript.Round.fr_loop
  have hbl : r.bytes.val.length = 1568 := r.bytes.property
  apply loop.spec_decr_nat (measure := fun st => 32 - st.2.val)
    (inv := fun st => st.2.val ≤ 32 ∧ st.1.len = r.len ∧
      st.1.bytes.val.take (r.len.val + st.2.val) = c ++ b.val.take st.2.val)
  · rintro ⟨q, i⟩ ⟨hi, hq1, hq2⟩
    unfold reference_transcript.Round.fr_loop.body
    simp only [reference_transcript.FIELD_ELEMENT_SIZE]
    dsimp only at hi hq1 hq2 ⊢
    split
    · have hi32 : i.val < 32 := by scalar_tac
      have hrl := hr.1
      step as ⟨x, hx2⟩
      step as ⟨i2, hi2⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3⟩
      refine ⟨by scalar_tac, hq1, ?_, by scalar_tac⟩
      rw [ha, hi3]
      have hql : q.bytes.val.length = 1568 := q.bytes.property
      simp only [Array.set_val_eq]
      rw [show r.len.val + (i.val + 1) = i2.val + 1 by rw [hi2, hq1]; omega,
        take_set_succ _ _ _ (by rw [hql, hi2, hq1]; omega),
        show i2.val = r.len.val + i.val by rw [hi2, hq1], hq2, List.append_assoc]
      congr 1
      rw [hx2, List.take_succ_eq_append_getElem (by simp; scalar_tac)]
    · have : i.val = 32 := by scalar_tac
      simp only [spec_ok]
      refine ⟨hq1, ?_⟩
      rw [this] at hq2
      rw [hq2, List.take_of_length_le (by simp)]
  · refine ⟨by simp, rfl, ?_⟩
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, List.take_zero,
      List.append_nil]
    exact hr.2

end Tx
