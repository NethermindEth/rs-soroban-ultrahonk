import FieldProof.VkRef
/-! Specs of develop's stored verifier in `src/reference_vk.rs`: `reload` of `store` gives the
same fields. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Vk

open Parser (numAt)
open Tx (seg be32 get_set_ne get_set_eq)
open PublicInputs (bytes beAcc beAcc_32)

/-- The bytes of `v` from the top give back its leading digits. -/
theorem beAcc_digits (b : ℕ → ℕ) (v N : ℕ) (n : ℕ) (hn : n ≤ N)
    (hb : ∀ k < N, b k = v / 256 ^ (N - 1 - k) % 256) :
    beAcc b n = v / 256 ^ (N - n) % 256 ^ n := by
  induction n with
  | zero => simp [beAcc, Nat.mod_one]
  | succ n ih =>
    simp only [beAcc]
    rw [ih (by omega), hb n (by omega), show N - n = (N - (n + 1)) + 1 by omega, pow_succ 256 (N - (n + 1)),
      ← Nat.div_div_eq_div_mul, show N - 1 - n = N - (n + 1) by omega]
    generalize v / 256 ^ (N - (n + 1)) = q
    rw [pow_succ', Nat.mod_mul]
    omega

/-- A word that holds `be32 v` has the number `v`. -/
theorem beNum_be32 (w : Array U8 32#usize) (v : ℕ) (hv : v < 2^256) (hw : w.val = be32 v) :
    Consistency.Core.beNum w = v := by
  rw [← beAcc_32, beAcc_digits (bytes w) v 32 32 le_rfl]
  · simp only [Nat.sub_self, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (by norm_num at hv ⊢; exact hv)
  · intro k hk
    unfold bytes
    rw [hw, getElem!_pos _ _ (by simpa using hk)]
    simp only [be32, List.getElem_map, List.getElem_range]
    rw [Tx.byte_val]

/-- `from_u64 x` holds `x`. -/
theorem from_u64_val (x : U64) : reference_public_inputs.from_u64 x ⦃ z => u256 z = x.val ⦄ := by
  apply spec_mono (PublicInputs.from_u64_spec x)
  rintro z ⟨hz, e⟩
  have hx : x.val < r := by have : x.val < 2^64 := by scalar_tac
                            unfold r; omega
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp e
  rwa [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hx] at this

/-- Bytes `o .. o + x.length` of `l` are `x`. -/
def At (l : List U8) (o : ℕ) (x : List U8) : Prop := ∀ j < x.length, l[o + j]! = x[j]!

/-- `put` writes `x` from byte `at` on and leaves the other bytes. -/
theorem put_spec (out : Array U8 1888#usize) (o : Usize) (x : Slice U8)
    (h : o.val + x.length ≤ 1888) :
    reference_vk.put out o x ⦃ out' => At out'.val o.val x.val ∧
      ∀ k, k < o.val ∨ o.val + x.length ≤ k → out'.val[k]! = out.val[k]! ⦄ := by
  unfold reference_vk.put reference_vk.put_loop
  apply loop.spec_decr_nat (measure := fun (st : Array U8 1888#usize × Usize) => x.length - st.2.val)
    (inv := fun (st : Array U8 1888#usize × Usize) => st.2.val ≤ x.length ∧
      (∀ j < st.2.val, st.1.val[o.val + j]! = x.val[j]!) ∧
      ∀ k, k < o.val ∨ o.val + x.length ≤ k → st.1.val[k]! = out.val[k]!)
  · rintro ⟨a, i⟩ ⟨hi, h1, h2⟩
    unfold reference_vk.put_loop.body
    dsimp only at hi h1 h2 ⊢
    split
    · have hil : i.val < x.length := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨p, hp⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [ha1]
        by_cases hji : j = i.val
        · subst hji
          rw [← hp, get_set_eq _ _ _ (by scalar_tac), hb, getElem!_pos]
        · rw [get_set_ne _ _ _ _ (by omega)]; exact h1 j (by omega)
      · intro k hk
        rw [ha1, get_set_ne _ _ _ _ (by omega)]
        exact h2 k hk
    · have : i.val = x.length := by scalar_tac
      simp only [spec_ok]
      rw [this] at h1
      exact ⟨h1, h2⟩
  · exact ⟨by simp, fun j hj => by simp at hj, fun k _ => rfl⟩

/-- A whole range of words, from its bytes. -/
theorem seg_of_at (l x : List U8) (o c : ℕ) (hx : x.length = 32 * c)
    (hl : 32 * (o + c) ≤ l.length) (h : At l (32 * o) x) : seg l o c = x := by
  apply List.ext_getElem (by rw [Tx.seg_length _ _ _ hl, hx])
  intro k h1 h2
  rw [← getElem!_pos, ← getElem!_pos, Tx.seg_get _ _ _ _ (by omega) hl, h k h2]

/-- Bytes `x` at `o` stay when only bytes outside them change. -/
theorem At.keep {l l' x : List U8} {o : ℕ} (h : At l o x)
    (hs : ∀ j < x.length, l'[o + j]! = l[o + j]!) : At l' o x :=
  fun j hj => by rw [hs j hj, h j hj]

/-- `to_bytes` writes the header words, then the commitments. -/
theorem to_bytes_spec (vk : reference_shplemini.VerificationKey) :
    reference_vk.to_bytes vk ⦃ b =>
      seg b.val 0 1 = be32 vk.log_circuit_size.val ∧ seg b.val 1 1 = be32 vk.num_public_inputs.val ∧
      seg b.val 2 1 = be32 vk.pub_inputs_offset.val ∧
      ∀ k < 28, seg b.val (3 + 2 * k) 2 = (vk.commitments.val[k]!).val ⦄ := by
  unfold reference_vk.to_bytes reference_vk.to_bytes_loop
  dsimp only
  step with from_u64_val as ⟨u0, hu0⟩
  step with Tx.encode_spec as ⟨e0, he0⟩
  step as ⟨s0, hs0⟩
  have l0 : s0.length = 32 := by scalar_tac
  have v0 : s0.val = be32 vk.log_circuit_size.val := by rw [hs0, ← hu0, ← he0]; simp [Array.to_slice]
  step with put_spec _ 0#usize s0 (by rw [l0]; simp) as ⟨o0, ha0, hk0⟩
  step with from_u64_val as ⟨u1, hu1⟩
  step with Tx.encode_spec as ⟨e1, he1⟩
  step as ⟨s1, hs1⟩
  have l1 : s1.length = 32 := by scalar_tac
  have v1 : s1.val = be32 vk.num_public_inputs.val := by rw [hs1, ← hu1, ← he1]; simp [Array.to_slice]
  step with put_spec _ 32#usize s1 (by rw [l1]; simp) as ⟨o1, ha1, hk1⟩
  step with from_u64_val as ⟨u2, hu2⟩
  step with Tx.encode_spec as ⟨e2, he2⟩
  step as ⟨s2, hs2⟩
  have l2 : s2.length = 32 := by scalar_tac
  have v2 : s2.val = be32 vk.pub_inputs_offset.val := by rw [hs2, ← hu2, ← he2]; simp [Array.to_slice]
  step with put_spec _ 64#usize s2 (by rw [l2]; simp) as ⟨o2, ha2, hk2⟩
  rw [v0] at ha0; rw [v1] at ha1; rw [v2] at ha2
  rw [l0] at hk0; rw [l1] at hk1; rw [l2] at hk2
  have a0 : At o2.val 0 (be32 vk.log_circuit_size.val) := by
    apply (ha0.keep _)
    intro j hj
    have : j < 32 := by simpa using hj
    simp only [Nat.zero_add]
    rw [hk2 j (by left; show j < 64; omega), hk1 j (by left; show j < 32; omega)]
  have a1 : At o2.val 32 (be32 vk.num_public_inputs.val) := by
    apply (ha1.keep _)
    intro j hj
    have : j < 32 := by simpa using hj
    exact hk2 _ (by left; show 32 + j < 64; omega)
  have a2 : At o2.val 64 (be32 vk.pub_inputs_offset.val) := ha2
  apply loop.spec_decr_nat (measure := fun (st : Array U8 1888#usize × Usize) => 28 - st.2.val)
    (inv := fun (st : Array U8 1888#usize × Usize) => st.2.val ≤ 28 ∧
      At st.1.val 0 (be32 vk.log_circuit_size.val) ∧
      At st.1.val 32 (be32 vk.num_public_inputs.val) ∧
      At st.1.val 64 (be32 vk.pub_inputs_offset.val) ∧
      ∀ k < st.2.val, At st.1.val (32 * (3 + 2 * k)) (vk.commitments.val[k]!).val)
  · rintro ⟨out, i⟩ ⟨hi, h0, h1, h2, hp⟩
    unfold reference_vk.to_bytes_loop.body
    dsimp only at hi h0 h1 h2 hp ⊢
    simp only [reference_shplemini.NUMBER_OF_PRECOMPUTED_ENTITIES,
      reference_transcript.FIELD_ELEMENT_SIZE, reference_transcript.GROUP_ELEMENT_SIZE]
    split
    · have hi28 : i.val < 28 := by scalar_tac
      step as ⟨m, hm⟩
      step as ⟨q, hq⟩
      step as ⟨at', hat⟩
      step as ⟨p, hpv⟩
      step as ⟨s, hs⟩
      have ls : s.length = 64 := by scalar_tac
      have vs : s.val = (vk.commitments.val[i.val]!).val := by
        rw [hs, getElem!_pos _ _ (by scalar_tac), ← hpv]; simp [Array.to_slice]
      have hav : at'.val = 32 * (3 + 2 * i.val) := by scalar_tac
      step with put_spec _ _ s (by rw [ls, hav]; omega) as ⟨out1, hw, hk⟩
      rw [ls] at hk
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · exact h0.keep fun j hj => hk _ (by left; have : j < 32 := by simpa using hj
                                           omega)
      · exact h1.keep fun j hj => hk _ (by left; have : j < 32 := by simpa using hj
                                           omega)
      · exact h2.keep fun j hj => hk _ (by left; have : j < 32 := by simpa using hj
                                           omega)
      · intro k hki
        by_cases hkk : k = i.val
        · subst hkk; rw [← vs, ← hav]; exact hw
        · exact (hp k (by omega)).keep fun j hj => hk _ (by
            left; have : j < 64 := by simpa using hj
            omega)
    · have : i.val = 28 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp
      have hl : out.val.length = 1888 := by simp
      refine ⟨seg_of_at _ _ 0 1 (by simp) (by omega) h0, seg_of_at _ _ 1 1 (by simp) (by omega) h1,
        seg_of_at _ _ 2 1 (by simp) (by omega) h2, fun k hk => ?_⟩
      exact seg_of_at _ _ _ 2 (by simp) (by omega) (hp k hk)
  · exact ⟨by simp, a0, a1, a2, fun k hk => by simp at hk⟩

/-- `load_vk_unchecked` reads the lowest 64 bits of each header word, then the commitments. -/
theorem load_unchecked_spec (b : Array U8 1888#usize) (pf : Slice U8) (hb : b.to_slice = pf) :
    reference_vk.load_vk_unchecked b ⦃ vk =>
      vk.log_circuit_size.val = numAt pf.val 0 % 2^64 ∧
      vk.num_public_inputs.val = numAt pf.val 1 % 2^64 ∧
      vk.pub_inputs_offset.val = numAt pf.val 2 % 2^64 ∧
      ∀ k < 28, (vk.commitments.val[k]!).val = seg pf.val (3 + 2 * k) 2 ⦄ := by
  unfold reference_vk.load_vk_unchecked reference_vk.load_vk_unchecked_loop
  have hl : pf.length = 1888 := by rw [← hb]; scalar_tac
  have hsv : lift (Array.to_slice b) = ok pf := by rw [hb]; rfl
  simp only [hsv, bind_ok]
  step with Parser.ref_word_spec { pos := 0#usize } pf 0 (by simp) (by omega) as ⟨w0, r0, hw0, hp0⟩
  step with low_u64_spec w0 as ⟨x0, hx0⟩
  step with Parser.ref_word_spec r0 pf 1 hp0 (by omega) as ⟨w1, r1, hw1, hp1⟩
  step with low_u64_spec w1 as ⟨x1, hx1⟩
  step with Parser.ref_word_spec r1 pf 2 hp1 (by omega) as ⟨w2, r2, hw2, hp2⟩
  step with low_u64_spec w2 as ⟨x2, hx2⟩
  rw [Parser.beNum_of_seg pf.val 0 w0 hw0 (by have : pf.val.length = pf.length := rfl
                                              omega)] at hx0
  rw [Parser.beNum_of_seg pf.val 1 w1 hw1 (by have : pf.val.length = pf.length := rfl
                                              omega)] at hx1
  rw [Parser.beNum_of_seg pf.val 2 w2 hw2 (by have : pf.val.length = pf.length := rfl
                                              omega)] at hx2
  apply spec_bind (Pₘ := fun (cs : Array (Array U8 64#usize) 28#usize) =>
    ∀ k < 28, (cs.val[k]!).val = seg pf.val (3 + 2 * k) 2)
  · apply loop.spec_decr_nat
      (measure := fun (st : reference_transcript.Reader × Array (Array U8 64#usize) 28#usize ×
        Usize) => 28 - st.2.2.val)
      (inv := fun st => st.2.2.val ≤ 28 ∧ st.1.pos.val = 32 * (3 + 2 * st.2.2.val) ∧
        ∀ k < st.2.2.val, (st.2.1.val[k]!).val = seg pf.val (3 + 2 * k) 2)
    · rintro ⟨rd, cs, i⟩ ⟨hi, hp, hc⟩
      unfold reference_vk.load_vk_unchecked_loop.body
      dsimp only at hi hp hc ⊢
      simp only [reference_shplemini.NUMBER_OF_PRECOMPUTED_ENTITIES]
      split
      · have hi28 : i.val < 28 := by scalar_tac
        simp only [hsv, bind_ok]
        step with Parser.ref_word_spec rd pf _ hp (by omega) as ⟨x, rd0, hx, hp0'⟩
        step with Parser.ref_word_spec rd0 pf _ hp0' (by omega) as ⟨y, rd1, hy, hp1'⟩
        step with Parser.from_xy_spec x y as ⟨g, hg⟩
        rw [hx, hy, Tx.seg_append] at hg
        step as ⟨cs1, hcs1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by rw [hp1', hi1]; ring, ?_, by omega⟩
        intro k hk
        rw [hcs1]
        by_cases hki : k = i.val
        · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hg
        · rw [get_set_ne _ _ _ _ hki]; exact hc k (by omega)
      · have : i.val = 28 := by scalar_tac
        simp only [spec_ok]
        rw [this] at hc; exact hc
    · exact ⟨by simp, by simpa using hp2, fun k hk => by simp at hk⟩
  · intro cs hcs
    simp only [spec_ok]
    exact ⟨hx0, hx1, hx2, hcs⟩

/-- A header word written by `to_bytes` holds its number. -/
theorem numAt_be32 (l : List U8) (o v : ℕ) (hv : v < 2^256) (hl : 32 * (o + 1) ≤ l.length)
    (h : seg l o 1 = be32 v) : numAt l o = v := by
  have h32 : (be32 v).length = (32#usize : Usize).val := by simp
  rw [← Parser.beNum_of_seg l o (Array.from (be32 v) h32) (by simp [h]) hl]
  exact beNum_be32 _ v hv (by simp)

/-- `reload` of `store v` holds the fields of `v` and its hash, when that is below `r`. -/
theorem reload_store_spec (v : reference_vk.Verifier) (hh : u256 v.vk_hash < r) :
    reference_vk.store v ⦃ sv => reference_vk.reload sv ⦃ w =>
      w.vk.log_circuit_size = v.vk.log_circuit_size ∧
      w.vk.num_public_inputs = v.vk.num_public_inputs ∧
      w.vk.pub_inputs_offset = v.vk.pub_inputs_offset ∧
      (∀ k < 28, (w.vk.commitments.val[k]!).val = (v.vk.commitments.val[k]!).val) ∧
      u256 w.vk_hash = u256 v.vk_hash ⦄ ⦄ := by
  unfold reference_vk.store
  step with to_bytes_spec v.vk as ⟨b, hb0, hb1, hb2, hbp⟩
  step with Tx.encode_spec v.vk_hash as ⟨h, hhv⟩
  unfold reference_vk.reload
  obtain ⟨s, hs⟩ : ∃ s, b.to_slice = s := ⟨_, rfl⟩
  have hsv : s.val = b.val := by rw [← hs]; simp [Array.to_slice]
  have hbl : b.val.length = 1888 := by simp
  step with load_unchecked_spec b s hs as ⟨k, hk0, hk1, hk2, hkp⟩
  step with Tx.decode_spec h as ⟨u, hu⟩
  rw [hsv] at hk0 hk1 hk2 hkp
  have b0 : v.vk.log_circuit_size.val < 2^64 := by scalar_tac
  have b1 : v.vk.num_public_inputs.val < 2^64 := by scalar_tac
  have b2 : v.vk.pub_inputs_offset.val < 2^64 := by scalar_tac
  rw [numAt_be32 _ _ _ (by omega) (by omega) hb0, Nat.mod_eq_of_lt b0] at hk0
  rw [numAt_be32 _ _ _ (by omega) (by omega) hb1, Nat.mod_eq_of_lt b1] at hk1
  rw [numAt_be32 _ _ _ (by omega) (by omega) hb2, Nat.mod_eq_of_lt b2] at hk2
  refine ⟨UScalar.eq_of_val_eq hk0, UScalar.eq_of_val_eq hk1, UScalar.eq_of_val_eq hk2,
    fun j hj => by rw [hkp j hj, hbp j hj], ?_⟩
  rw [hu, beNum_be32 h _ (by have := Library.r_lt; omega) hhv, Nat.mod_eq_of_lt hh]

end Vk
