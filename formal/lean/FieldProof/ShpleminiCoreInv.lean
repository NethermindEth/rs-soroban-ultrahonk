import FieldProof.ShpleminiCoreOps
/-! The squares, the opening denominators and their checked batch inverse in
`ultrahonk_core::shplemini`, on a `HostLog`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-! ### Squares and denominators -/

/-! ### Batch inversion -/

/-! ### The hint -/

/-- The bytes of the next inverse answer: zeros past the end. -/
def hintBytes (log : host_log.HostLog) : Array U8 32#usize :=
  log.answers.inverses.val.getD log.hints.val.length (Array.repeat 32#usize 0#u8)

/-- The next inverse answer, read modulo `r`. -/
def hint (log : host_log.HostLog) : F := (Consistency.Core.beNum (hintBytes log) : F)

/-- `log'` is `log` with the hint request `x` appended, and nothing else changed. -/
def Hinted (log : host_log.HostLog) (x : F) (log' : host_log.HostLog) : Prop :=
  log' = { log with hints := log'.hints } ∧ log'.hints.val = log.hints.val ++ [wordsOf x]

/-- The host instance of `HostLog`. -/
abbrev HI := host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64

theorem digest_at_v (a : Slice (Array U8 32#usize)) (i : Usize) :
    host_log.digest_at a i ⦃ d => d = a.val.getD i.val (Array.repeat 32#usize 0#u8) ⦄ := by
  unfold host_log.digest_at
  dsimp only
  split
  · rename_i h
    have h' : i.val < a.val.length := by simpa using h
    step as ⟨x, hx⟩
    rw [hx, List.getD_eq_getElem _ _ h']
  · rename_i h
    have h' : a.val.length ≤ i.val := by simpa using h
    simp only [spec_ok]
    rw [List.getD_eq_default _ _ h']

/-- The words of a nonzero scalar are not all zero. -/
theorem same_words_zero (X : F) (h0 : X ≠ 0) :
    host_log.same_words (wordsOf X) (Array.repeat 4#usize 0#u64) ⦃ b => b = false ⦄ := by
  have hx : X.val < 2 ^ 256 := (ZMod.val_lt X).trans Library.r_lt
  have hw : ∀ k, (w64 X.val k).val = X.val / 2 ^ (64 * k) % 2 ^ 64 := fun k => by unfold w64; rfl
  have hne : X.val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero X).mp e)
  have key : ¬ ((w64 X.val 0).val = 0 ∧ (w64 X.val 1).val = 0 ∧ (w64 X.val 2).val = 0 ∧
      (w64 X.val 3).val = 0) := by
    rw [hw, hw, hw, hw]
    norm_num at hx ⊢
    omega
  have e : ∀ i : Usize, ∀ hi : i.val < 4, Array.index_usize (wordsOf X) i = ok (w64 X.val i.val) := by
    intro i hi
    rw [index_ok' (wordsOf X) i (by simpa using hi)]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, k = i.val := ⟨_, rfl⟩
    rw [← hk] at hi ⊢
    interval_cases k <;> simp [wordsOf, Array.make]
  have z : ∀ i : Usize, i.val < 4 →
      Array.index_usize (Array.repeat 4#usize 0#u64) i = ok 0#u64 := by
    intro i hi
    rw [index_ok' _ i (by simpa using hi)]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, k = i.val := ⟨_, rfl⟩
    rw [← hk] at hi ⊢
    interval_cases k <;> simp [Array.repeat]
  unfold host_log.same_words
  rw [e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), z _ (by simp), z _ (by simp),
    z _ (by simp), z _ (by simp)]
  simp only [bind_ok]
  have c : ∀ k, (w64 X.val k = 0#u64 ↔ (w64 X.val k).val = 0) := fun k =>
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [c]
  split
  · split
    · split
      · simp only [spec_ok, decide_eq_false_iff_not]
        intro h3
        exact key ⟨by assumption, by assumption, by assumption, h3⟩
      · simp
    · simp
  · simp

/-- The host's inverse of a nonzero `X`: it logs the request and returns the next answer. On zero
the real host traps, and `HostLog` panics. -/
theorem fr_inverse_v (log : host_log.HostLog) (hh : log.hints.val.length < Usize.max) (x : A9)
    (X : F) (hx : FV x X) (h0 : X ≠ 0) :
    HI.fr_inverse log x ⦃ y log' => FV y (hint log) ∧ Hinted log X log' ⦄ := by
  show host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.fr_inverse log x ⦃ _ ⦄
  unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.fr_inverse
    host_log.HostLog.inverse_words
  step with to_plain_v x X hx as ⟨p, hp⟩
  step with to_words_v p X hp as ⟨w, hw⟩
  subst hw
  step with same_words_zero X h0 as ⟨b, hb⟩
  subst hb
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ite_true, bind_ok]
  step with digest_at_v _ _ as ⟨d, hd⟩
  step with alloc.vec.Vec.push_spec log.hints (wordsOf X) hh as ⟨v, hv⟩
  step with PublicInputs.from_array_v d as ⟨f, hf⟩
  have hdd : d = hintBytes log := by rw [hd]; simp [hintBytes]
  refine ⟨by rw [hint, ← hdd]; exact hf, rfl, by rw [hv]⟩

end Shplemini.Core
