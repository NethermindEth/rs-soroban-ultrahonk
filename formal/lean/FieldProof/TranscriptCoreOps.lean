import FieldProof.TranscriptBytes
import FieldProof.TranscriptHostLog
/-! Specs of the core transcript's helpers (`ultrahonk_core::transcript`) over any `Keccak` that answers from `D` (`Sim`):
`Words::take`, `rehash` and `round_challenge`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Rel.Core (FV)

theorem fes : ultrahonk_core.types.FIELD_ELEMENT_SIZE = 32#usize := by
  unfold ultrahonk_core.types.FIELD_ELEMENT_SIZE; rfl

/-- `Words::take` splits off the next `count` words. -/
theorem take_spec (w : Slice U8) (count : Usize) (h : 32 * count.val ≤ w.length) :
    ultrahonk_core.transcript.Words.take w count ⦃ head tail =>
      head.val = w.val.take (32 * count.val) ∧ tail.val = w.val.drop (32 * count.val) ⦄ := by
  unfold ultrahonk_core.transcript.Words.take
  rw [fes]
  step as ⟨i, hi⟩
  step as ⟨head, tail, h1, h2, h3, h4⟩
  simp only [hi] at h3 h4
  rw [Nat.mul_comm] at h3 h4
  exact ⟨h3, h4⟩

/-- The first `|A| + |W|` bytes after writing `A` at 0 and `W` at `|A|`. -/
theorem round_bytes {α : Type} (Z A W : List α) (hA : A.length = 32)
    (hW : 32 + W.length ≤ Z.length) :
    ((Z.setSlice! 0 A).setSlice! 32 W).slice 0 (32 + W.length) = A ++ W := by
  rw [setSlice_eq _ _ _ (by simp; omega), setSlice_eq _ _ _ (by simp; omega)]
  simp [List.slice, List.take_append, hA]

/-- `rehash` hashes the 32 bytes of the previous challenge. -/
theorem rehash_spec (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ)
    (m : M) (hs : R s m) (hk : m.lens.length < 64) (prev : Array U32 9#usize) (x : F)
    (hp : FV prev x) :
    ultrahonk_core.transcript.rehash I s prev ⦃ f s' =>
      FV f (chal D m.lens.length : F) ∧ R s' (m.hash (be32 x.val)) ⦄ := by
  unfold ultrahonk_core.transcript.rehash
  step with to_bytes_spec prev x hp as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have hbv : b.val = be32 x.val := by rw [hb, ← ha]; simp [Array.to_slice]
  have hb32 : b.val.length = 32 := by rw [hbv]; simp
  apply spec_bind (K.hash s m hs b (by scalar_tac) hk)
  rintro ⟨d, s'⟩ ⟨hd, hs'⟩
  subst hd
  apply spec_bind (to_challenge_spec D _)
  intro f hf
  simp only [spec_ok, uncurry']
  exact ⟨hf, by rw [← hbv]; exact hs'⟩

/-- `round_challenge` hashes the previous challenge and `words`. -/
theorem round_challenge_spec (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (prev : Array U32 9#usize) (x : F) (hp : FV prev x) (words : Slice U8)
    (hw : words.length ≤ 1536) :
    ultrahonk_core.transcript.round_challenge I s prev words ⦃ f s' =>
      FV f (chal D m.lens.length : F) ∧ R s' (m.hash (be32 x.val ++ words.val)) ⦄ := by
  unfold ultrahonk_core.transcript.round_challenge
  rw [fes]
  step as ⟨len, hlen⟩
  step as ⟨s0, back, h0, h1, h2⟩
  step with to_bytes_spec prev x hp as ⟨a, ha⟩
  step as ⟨s1, s1_post⟩
  step as ⟨s2, s2_post⟩
  step as ⟨s3, index_mut_back1, s3_post, s3_post1, s3_post2⟩
  have hs3 : s3.length = words.length := by scalar_tac
  step as ⟨s4, s4_post⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s5, s5_post, s5_post1⟩
  have hwl : words.val.length = words.length := rfl
  have h5 : s5.val = be32 x.val ++ words.val := by
    rw [s5_post]
    simp only [Array.to_slice, Slice.from_val]
    rw [s3_post2, s4_post, h2, s2_post, s1_post]
    simp only [Array.to_slice, Slice.from_val, ha]
    have hz : (Array.repeat 1568#usize 0#u8).val.length = 1568 := (Array.repeat 1568#usize 0#u8).property
    have := round_bytes (Array.repeat 1568#usize 0#u8).val (be32 x.val) words.val (by simp)
      (by rw [hz]; scalar_tac)
    rw [hlen, ← this]
    rfl
  apply spec_bind (K.hash s m hs s5 (by scalar_tac) hk)
  rintro ⟨d, s'⟩ ⟨hd, hs'⟩
  subst hd
  apply spec_bind (to_challenge_spec D _)
  intro f hf
  simp only [spec_ok, uncurry']
  exact ⟨hf, by rw [← h5]; exact hs'⟩

end Tx
