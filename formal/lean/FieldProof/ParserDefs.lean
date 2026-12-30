import FieldProof.TranscriptReader
/-! The model both proof parsers are proven against: the number each word of the proof holds,
and the lexicographic comparison of 32 big-endian bytes. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)

open PublicInputs (bytes beAcc beAcc_lt beAcc_32)

/-- The big-endian number of word `o` of `pf`. -/
def numAt (pf : List U8) (o : ℕ) : ℕ := beAcc (fun k => (pf[32 * o + k]!).val) 32

/-- `beAcc` reads only the first `n` bytes. -/
theorem beAcc_congr (a b : ℕ → ℕ) (n : ℕ) (h : ∀ k < n, a k = b k) : beAcc a n = beAcc b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [beAcc]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]

/-- A word read from `pf` holds `numAt`. -/
theorem beNum_of_seg (pf : List U8) (o : ℕ) (w : Array U8 32#usize) (hw : w.val = seg pf o 1)
    (hl : 32 * (o + 1) ≤ pf.length) : Consistency.Core.beNum w = numAt pf o := by
  rw [← beAcc_32]
  unfold numAt
  apply beAcc_congr
  intro k hk
  unfold bytes
  rw [hw, Tx.seg_get pf o 1 k (by omega) (by omega)]

/-- The reference `word` reads word `o` of the proof. -/
theorem ref_word_spec (rd : reference_transcript.Reader) (pf : Slice U8) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 1) ≤ pf.length) :
    reference_transcript.Reader.word rd pf ⦃ w rd' =>
      w.val = seg pf.val o 1 ∧ rd'.pos.val = 32 * (o + 1) ⦄ := by
  unfold reference_transcript.Reader.word reference_transcript.Reader.word_loop
  apply spec_bind (Pₘ := fun (st : reference_transcript.Reader × Array U8 32#usize) =>
    st.1 = rd ∧ ∀ k < 32, st.2.val[k]! = pf.val[32 * o + k]!)
  · apply loop.spec_decr_nat (measure := fun st => 32 - st.2.val)
      (inv := fun st => st.2.val ≤ 32 ∧ ∀ k < st.2.val, st.1.val[k]! = pf.val[32 * o + k]!)
    · rintro ⟨out, i⟩ ⟨hi, ho⟩
      unfold reference_transcript.Reader.word_loop.body
      dsimp only at hi ho ⊢
      split
      · have hi32 : i.val < 32 := by scalar_tac
        have hpl : pf.length = pf.val.length := rfl
        step as ⟨i1, hi1⟩
        step as ⟨x, hx⟩
        step as ⟨a, ha⟩
        step as ⟨i3, hi3⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        rw [ha]
        by_cases hki : k = i.val
        · subst hki
          have e : i1.val = 32 * o + i.val := by omega
          rw [get_set_eq _ _ _ (by simpa using hi32), hx, getElem!_pos _ _ (by scalar_tac)]
          simp only [e]
        · rw [get_set_ne _ _ _ _ hki]
          exact ho k (by omega)
      · have : i.val = 32 := by scalar_tac
        simp only [spec_ok]
        exact ⟨by simp, fun k hk => ho k (by omega)⟩
    · exact ⟨by simp, fun k hk => by simp at hk⟩
  · intro st hst
    obtain ⟨rd1, out⟩ := st
    obtain ⟨h1, h2⟩ := hst
    dsimp only at h1 h2 ⊢
    subst h1
    simp only [reference_transcript.FIELD_ELEMENT_SIZE]
    step as ⟨i, hi⟩
    refine ⟨?_, by omega⟩
    have hpl : pf.length = pf.val.length := rfl
    apply List.ext_getElem (by rw [Tx.seg_length _ _ _ (by omega)]; simp)
    intro k hk1 hk2
    have hk : k < 32 := by simpa using hk1
    rw [← getElem!_pos, ← getElem!_pos, h2 k hk, Tx.seg_get _ _ _ _ (by omega) (by omega)]

end Parser
