import FieldProof.TranscriptRound
import FieldProof.TranscriptRefDefs
/-! Specs of develop's `Round` operations in `src/reference_transcript.rs`: `new`, `fr`,
`point`, `after` and `challenge` over any `Keccak` that answers from `D` (`Sim`). -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Claims (U4)

theorem RR_le (r : reference_transcript.Round) (c : List U8) (hr : RR r c) : c.length ≤ 1568 := by
  have hbl : r.bytes.val.length = 1568 := r.bytes.property
  have := congrArg List.length hr.2
  rw [List.length_take, hbl] at this
  omega

/-- The bytes loop of `Round::point` writes `p` after the content. -/
theorem point_loop_spec (r : reference_transcript.Round) (c : List U8) (hr : RR r c)
    (hc : c.length + 64 ≤ 1568) (b : Array U8 64#usize) :
    reference_transcript.Round.point_loop r b 0#usize ⦃ r' =>
      r'.len = r.len ∧ r'.bytes.val.take (r.len.val + 64) = c ++ b.val ⦄ := by
  unfold reference_transcript.Round.point_loop
  have hbl : r.bytes.val.length = 1568 := r.bytes.property
  apply loop.spec_decr_nat (measure := fun st => 64 - st.2.val)
    (inv := fun st => st.2.val ≤ 64 ∧ st.1.len = r.len ∧
      st.1.bytes.val.take (r.len.val + st.2.val) = c ++ b.val.take st.2.val)
  · rintro ⟨q, i⟩ ⟨hi, hq1, hq2⟩
    unfold reference_transcript.Round.point_loop.body
    simp only [reference_transcript.GROUP_ELEMENT_SIZE]
    dsimp only at hi hq1 hq2 ⊢
    split
    · have hi64 : i.val < 64 := by scalar_tac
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
    · have : i.val = 64 := by scalar_tac
      simp only [spec_ok]
      refine ⟨hq1, ?_⟩
      rw [this] at hq2
      rw [hq2, List.take_of_length_le (by simp)]
  · refine ⟨by simp, rfl, ?_⟩
    simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, List.take_zero,
      List.append_nil]
    exact hr.2

theorem new_spec : reference_transcript.Round.new ⦃ r => RR r [] ⦄ := by
  unfold reference_transcript.Round.new
  simp [RR]

/-- `Round::fr` appends the 32 bytes of `x`. -/
theorem rfr_spec (r : reference_transcript.Round) (c : List U8) (hr : RR r c)
    (hc : c.length + 32 ≤ 1568) (x : U4) :
    reference_transcript.Round.fr r x ⦃ r' => RR r' (c ++ be32 (u256 x)) ⦄ := by
  unfold reference_transcript.Round.fr
  step with encode_spec x as ⟨b, hb⟩
  step with fr_loop_spec r c hr hc b as ⟨r1, h1, h2⟩
  have hrl := hr.1
  have hlen : r1.len.val + 32 ≤ 1568 := by rw [h1]; omega
  simp only [reference_transcript.FIELD_ELEMENT_SIZE]
  step as ⟨i, hi⟩
  refine ⟨?_, ?_⟩
  · simp only; rw [hi, h1]; simp; omega
  · rw [hi, h1]
    rw [h2, hb]

/-- `Round::point` appends the 64 bytes of `p`. -/
theorem rpoint_spec (r : reference_transcript.Round) (c : List U8) (hr : RR r c)
    (hc : c.length + 64 ≤ 1568) (p : Array U8 64#usize) :
    reference_transcript.Round.point r p ⦃ r' => RR r' (c ++ p.val) ⦄ := by
  unfold reference_transcript.Round.point
  step with point_loop_spec r c hr hc p as ⟨r1, h1, h2⟩
  have hrl := hr.1
  have hlen : r1.len.val + 64 ≤ 1568 := by rw [h1]; omega
  simp only [reference_transcript.GROUP_ELEMENT_SIZE]
  step as ⟨i, hi⟩
  refine ⟨?_, ?_⟩
  · simp only; rw [hi, h1]; simp; omega
  · rw [hi, h1]
    rw [h2]

/-- `Round::after` holds the 32 bytes of the previous challenge. -/
theorem after_spec (x : U4) :
    reference_transcript.Round.after x ⦃ r => RR r (be32 (u256 x)) ⦄ := by
  unfold reference_transcript.Round.after
  step with new_spec as ⟨r, hr⟩
  apply spec_mono (rfr_spec r [] hr (by simp) x)
  intro r' h
  simpa using h

/-- `Round::challenge` hashes the content and gives the challenge of the call. -/
theorem rchallenge_spec (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (r : reference_transcript.Round) (c : List U8) (hr : RR r c) :
    reference_transcript.Round.challenge I r s ⦃ u s' =>
      u256 u = chal D m.lens.length ∧ R s' (m.hash c) ⦄ := by
  unfold reference_transcript.Round.challenge
  have hcl := RR_le r c hr
  have hbl : r.bytes.val.length = 1568 := r.bytes.property
  step as ⟨x, hx, hxl⟩
  have hxc : x.val = c := by
    rw [hx, ← hr.2]
    simp [List.slice, Array.to_slice]
  apply spec_mono (hash_to_fr_of I _ D _ s x (K.hash s m hs x (by scalar_tac) hk))
  rintro ⟨u, s'⟩ ⟨hu, hs'⟩
  exact ⟨hu, by rw [← hxc]; exact hs'⟩

end Tx
