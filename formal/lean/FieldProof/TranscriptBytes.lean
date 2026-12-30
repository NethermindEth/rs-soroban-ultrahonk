import FieldProof.TranscriptDefs
/-! Byte encodings in the transcript proof: the core's `Fr::to_bytes` and develop's `encode`
both give `be32` of the canonical value; develop's `be_number` and `decode` read 32 big-endian
bytes. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv Rm)
open Rel.Core (FV)
open Claims (U4)

theorem toLEBytes_get : ∀ (w : ℕ) (b : BitVec w) (j : ℕ) (h : j < b.toLEBytes.length),
    (b.toLEBytes[j]).toNat = b.toNat / 256 ^ j % 256 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro b j h
    by_cases hw : w > 0
    · have e : b.toLEBytes = b.setWidth 8 :: BitVec.toLEBytes ((b >>> 8).setWidth (w - 8)) := by
        rw [BitVec.toLEBytes]; simp [hw]
      simp only [e] at h ⊢
      cases j with
      | zero => simp [BitVec.toNat_setWidth]
      | succ j =>
        simp only [List.getElem_cons_succ]
        simp only [List.length_cons] at h
        have hl := BitVec.toLEBytes_length ((b >>> 8).setWidth (w - 8))
        have hw8 : w ≥ 8 := by omega
        rw [ih (w - 8) (by omega) _ j (by omega)]
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
        have hb := b.isLt
        have : b.toNat >>> 8 < 2 ^ (w - 8) := by
          rw [Nat.shiftRight_eq_div_pow]
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          rwa [show w - 8 + 8 = w by omega]
        rw [Nat.mod_eq_of_lt this, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ]
        norm_num [mul_comm]
        rw [pow_succ']
    · have : b.toLEBytes = [] := by rw [BitVec.toLEBytes]; simp [hw]
      simp [this] at h

/-- The 8 big-endian bytes of `w`. -/
def be8 (w : ℕ) : List U8 := (List.range 8).map fun i => byte (w / 256 ^ (7 - i))

theorem u64_be (w : U64) : List.map (@UScalar.mk UScalarTy.U8) w.bv.toBEBytes = be8 w.val := by
  apply List.ext_getElem (by simp [be8, BitVec.toBEBytes])
  intro i h1 h2
  simp only [be8, List.length_map, List.length_range] at h2
  simp only [List.getElem_map, be8, List.getElem_range, BitVec.toBEBytes, List.getElem_reverse]
  apply UScalar.eq_of_val_eq
  rw [byte_val]
  simp only [UScalar.val]
  have hl : w.bv.toLEBytes.length = 8 := by simp
  rw [toLEBytes_get _ _ _ (by omega)]
  congr 3
  omega

theorem be32_words (w0 w1 w2 w3 : ℕ) (h0 : w0 < 2^64) (h1 : w1 < 2^64) (h2 : w2 < 2^64)
    (_h3 : w3 < 2^64) :
    be32 (w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192) = be8 w3 ++ be8 w2 ++ be8 w1 ++ be8 w0 := by
  symm
  apply eq_be32 _ _ (by simp [be8])
  intro i hi
  rw [getElem!_pos _ _ (by simp [be8]; omega)]
  interval_cases i <;> simp [be8, byte_val] <;> omega

theorem setSlice_eq {α : Type} (s W : List α) (i : ℕ) (h : i + W.length ≤ s.length) :
    s.setSlice! i W = s.take i ++ W ++ s.drop (i + W.length) := by
  unfold List.setSlice!
  have : min W.length (s.length - i) = W.length := by omega
  simp only [this, List.take_length]

theorem set4 {α : Type} (Z B3 B2 B1 B0 : List α) (hz : Z.length = 32) (h3 : B3.length = 8)
    (h2 : B2.length = 8) (h1 : B1.length = 8) (h0 : B0.length = 8) :
    (((Z.setSlice! 0 B3).setSlice! 8 B2).setSlice! 16 B1).setSlice! 24 B0 = B3 ++ B2 ++ B1 ++ B0 := by
  rw [setSlice_eq _ _ _ (by simp [*]), setSlice_eq _ _ _ (by simp [*]),
    setSlice_eq _ _ _ (by simp [*]), setSlice_eq _ _ _ (by simp [*])]
  simp [List.take_append, List.drop_append, h3, h2, h1, h0, hz]
  rw [List.take_of_length_le (l := B3) (by omega), List.take_of_length_le (l := B3) (by omega),
    List.take_of_length_le (l := B2) (by omega)]

theorem to_be_bytes_spec (l : Array U32 9#usize) (hl : Limbs29 l) (h : value l < 2^256) :
    ultrahonk_core.field.to_be_bytes l ⦃ b => b.val = be32 (value l) ⦄ := by
  unfold ultrahonk_core.field.to_be_bytes
  step with to_words_spec l hl h as ⟨a, ha⟩
  step*
  have hv : value l = w0.val + w1.val * 2^64 + w2.val * 2^128 + w3.val * 2^192 := by
    rw [← ha]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, w0_post, w1_post, w2_post,
      w3_post]
    have hal : a.val.length = 4 := by simp
    rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
      getElem!_pos _ _ (by omega)]
    ring
  rw [hv, be32_words _ _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)]
  rw [s9_post2, s11_post, s10_post, s6_post2, s8_post, s7_post, s3_post2, s5_post, s4_post,
    s_post2, s2_post, s1_post]
  simp only [Array.to_slice, Slice.from_val, a1_post, a2_post, a3_post, a4_post, u64_be]
  have e8 : ∀ w : ℕ, (be8 w).length = 8 := fun w => by simp [be8]
  exact set4 _ _ _ _ _ (by simp) (e8 _) (e8 _) (e8 _) (e8 _)

/-- `Fr::to_bytes` of an element holding `x` is `be32` of the canonical value of `x`. -/
theorem to_bytes_spec (c : Array U32 9#usize) (x : F) (hc : FV c x) :
    ultrahonk_core.field.Fr.to_bytes c ⦃ b => b.val = be32 x.val ⦄ := by
  unfold ultrahonk_core.field.Fr.to_bytes
  apply spec_bind (Products.from_mont_spec c hc.1)
  rintro d ⟨hd, hdr, e⟩
  apply spec_mono (to_be_bytes_spec d hd (by have := Library.r_lt; omega))
  intro b hb
  rw [hb]
  congr 1
  have e' := (Claims.modEq_iff_cast _ _).mp e
  push_cast at e'
  have hv : (value d : F) = fv c :=
    (eq_mul_inv_iff_mul_eq₀ Sumcheck.Rm_ne).mpr (show (value d : F) * Rm = value c by
      unfold Rm; exact e')
  rw [← hc.2, ← hv, ZMod.val_natCast, Nat.mod_eq_of_lt hdr]

/-- `to_words` copies the limbs. -/
theorem uint_to_words_spec (z : U4) :
    crypto_bigint.uint.Uint.to_words z ⦃ w => ∀ k < 4, (w.val[k]!).val = word z k ⦄ := by
  unfold crypto_bigint.uint.Uint.to_words crypto_bigint.uint.Uint.to_words_loop
  apply loop.spec_decr_nat (measure := fun s => 4 - s.2.val)
    (inv := fun s => s.2.val ≤ 4 ∧ ∀ k < s.2.val, (s.1.val[k]!).val = word z k)
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold crypto_bigint.uint.Uint.to_words_loop.body
    dsimp only at hi ha ⊢
    split
    · have hz : z.limbs.length = 4 := by simp
      have hi4 : i.val < 4 := by scalar_tac
      step as ⟨l, hle⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      intro k hk
      rw [ha1]
      by_cases hki : k = i.val
      · subst hki
        rw [get_set_eq _ _ _ (by simpa using hi4), hle, word, getElem!_pos _ _ (by simpa using hi4)]
      · rw [get_set_ne _ _ _ _ hki]
        exact ha k (by omega)
    · have : i.val = 4 := by scalar_tac
      simp only [spec_ok]
      intro k hk
      exact ha k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- Byte `i` of `be32 x`, from the four 64-bit words of `x`. -/
theorem be32_byte (W : ℕ → ℕ) (hW : ∀ j < 4, W j < 2^64) (i : ℕ) (hi : i < 32) :
    (W 0 + W 1 * 2^64 + W 2 * 2^128 + W 3 * 2^192) / 256 ^ (31 - i) % 256
      = W (3 - i / 8) / 2 ^ (56 - 8 * (i % 8)) % 256 := by
  have := hW 0 (by omega); have := hW 1 (by omega); have := hW 2 (by omega)
  have := hW 3 (by omega)
  interval_cases i <;> simp <;> omega

theorem encode_loop_spec (z : U4) (w : Array U64 4#usize)
    (hw : ∀ k < 4, (w.val[k]!).val = word z k) :
    reference_transcript.encode_loop w (Array.repeat 32#usize 0#u8) 0#usize ⦃ out =>
      ∀ k < 32, (out.val[k]!).val = word z (3 - k / 8) / 2 ^ (56 - 8 * (k % 8)) % 256 ⦄ := by
    unfold reference_transcript.encode_loop
    apply loop.spec_decr_nat (measure := fun s => 32 - s.2.val)
      (inv := fun s => s.2.val ≤ 32 ∧ ∀ k < s.2.val, (s.1.val[k]!).val =
        word z (3 - k / 8) / 2 ^ (56 - 8 * (k % 8)) % 256)
    · rintro ⟨out, i⟩ ⟨hi, ho⟩
      unfold reference_transcript.encode_loop.body
      dsimp only at hi ho ⊢
      split
      · have hi32 : i.val < 32 := by scalar_tac
        step*
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        rw [a_post]
        by_cases hki : k = i.val
        · subst hki
          rw [get_set_eq _ _ _ (by simpa using hi32), i7_post, UScalar.cast_val_eq, i6_post,
            word_post, ← getElem!_pos, hw _ (by omega), Nat.shiftRight_eq_div_pow, i5_post,
            i4_post, i3_post, i2_post, i1_post]
          rfl
        · rw [get_set_ne _ _ _ _ hki]
          exact ho k (by omega)
      · have : i.val = 32 := by scalar_tac
        simp only [spec_ok]
        intro k hk
        exact ho k (by omega)
    · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `encode z` is `be32` of the number `z`. -/
theorem encode_spec (z : U4) : reference_transcript.encode z ⦃ b => b.val = be32 (u256 z) ⦄ := by
  unfold reference_transcript.encode
  apply spec_bind (uint_to_words_spec z)
  intro w hw
  apply spec_mono (encode_loop_spec z w hw)
  · intro out ho
    apply eq_be32 _ _ (by simp)
    intro i hi
    rw [ho i hi]
    have hW : ∀ j < 4, word z j < 2^64 := fun j _ => by unfold word; scalar_tac
    rw [Library.u256_eq, Library.wN]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Library.W]
    rw [← be32_byte (word z) hW i hi]
    simp [word]

/-- `be_number w` is the big-endian number of `w`. -/
theorem be_number_spec (w : Array U8 32#usize) :
    reference_transcript.be_number w ⦃ n => u256 n = Consistency.Core.beNum w ⦄ :=
  PublicInputs.be_number_spec w

/-- `decode w` is the big-endian number of `w` modulo `r`. -/
theorem decode_spec (w : Array U8 32#usize) :
    reference_transcript.decode w ⦃ z => u256 z = Consistency.Core.beNum w % r ⦄ := by
  unfold reference_transcript.decode
  apply spec_bind (be_number_spec w)
  intro n hn
  apply spec_mono (Library.reduce_spec n)
  intro u hu
  rw [hu, hn]

/-- Develop's `hash_to_fr` hashes `x` and gives the challenge of the call. -/
theorem hash_to_fr_of {κ : Type} (I : ultrahonk_core.transcript.Keccak κ) (R : κ → Prop)
    (D : Slice (Array U8 32#usize)) (k : ℕ) (s : κ) (x : Slice U8)
    (h : I.hash s x ⦃ d s' => d = dig D k ∧ R s' ⦄) :
    reference_transcript.hash_to_fr I s x ⦃ u s' => u256 u = chal D k ∧ R s' ⦄ := by
  unfold reference_transcript.hash_to_fr
  apply spec_bind h
  rintro ⟨d, s'⟩ ⟨hd, hs'⟩
  subst hd
  apply spec_bind (decode_spec _)
  intro u hu
  exact (spec_ok _).mpr ⟨hu, hs'⟩

/-- The core's `to_challenge` of digest `k` holds challenge `k`. -/
theorem to_challenge_spec (D : Slice (Array U8 32#usize)) (k : ℕ) :
    ultrahonk_core.transcript.to_challenge (dig D k) ⦃ f => FV f (chal D k : F) ⦄ := by
  unfold ultrahonk_core.transcript.to_challenge
  apply spec_mono (PublicInputs.from_array_v _)
  intro f hf
  refine ⟨hf.1, ?_⟩
  rw [hf.2, chal, Sumcheck.cast_mod]

end Tx
