import FieldProof.VkStore
/-! Specs of the core's stored key in `ultrahonk-core`, `vk.rs`: `reload_vk` of `store_vk` gives
the same key and hash. So the key path of the optimised contract, load, store and reload, has the
spec of `load_vk`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Vk

open Parser (numAt)
open Tx (seg dig be32 be8 get_set_ne get_set_eq)
open Rel.Core (FV)

/-- The core's host operations of a `HostLog`. -/
abbrev LH := host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64

/-- The core's `put` writes `x` from byte `at` on and leaves the other bytes. -/
theorem core_put_spec (out : Array U8 1888#usize) (o : Usize) (x : Slice U8)
    (h : o.val + x.length ≤ 1888) :
    ultrahonk_core.vk.put out o x ⦃ out' => At out'.val o.val x.val ∧
      ∀ k, k < o.val ∨ o.val + x.length ≤ k → out'.val[k]! = out.val[k]! ⦄ := by
  unfold ultrahonk_core.vk.put ultrahonk_core.vk.put_loop
  apply loop.spec_decr_nat (measure := fun (st : Array U8 1888#usize × Usize) => x.length - st.2.val)
    (inv := fun (st : Array U8 1888#usize × Usize) => st.2.val ≤ x.length ∧
      (∀ j < st.2.val, st.1.val[o.val + j]! = x.val[j]!) ∧
      ∀ k, k < o.val ∨ o.val + x.length ≤ k → st.1.val[k]! = out.val[k]!)
  · rintro ⟨a, i⟩ ⟨hi, h1, h2⟩
    unfold ultrahonk_core.vk.put_loop.body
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

/-- A number below `2^64` fills the last eight bytes of its word. -/
theorem be32_small (v : ℕ) (hv : v < 2^64) : be32 v = List.replicate 24 0#u8 ++ be8 v := by
  have h := Tx.be32_words v 0 0 0 hv (by norm_num) (by norm_num) (by norm_num)
  simp only [Nat.zero_mul, Nat.add_zero] at h
  have h0 : be8 0 = List.replicate 8 0#u8 := by
    apply List.ext_getElem (by simp [be8])
    intro i h1 h2
    simp only [be8, List.getElem_map, List.getElem_replicate, Nat.zero_div]
    apply UScalar.eq_of_val_eq
    rw [Tx.byte_val]; rfl
  rw [h, h0, List.replicate_append_replicate, List.replicate_append_replicate]

/-- Zeros, then eight bytes of `v`, are the word of `v`. -/
theorem word_at (l : List U8) (o v : ℕ) (hv : v < 2^64) (hz : ∀ j < 24, l[o + j]! = 0#u8)
    (h : At l (o + 24) (be8 v)) : At l o (be32 v) := by
  have h8 : (be8 v).length = 8 := by simp [be8]
  intro j hj
  have hj : j < 32 := by simpa using hj
  rw [be32_small v hv]
  by_cases hj24 : j < 24
  · rw [hz j hj24, getElem!_pos _ _ (by simp [h8]; omega), List.getElem_append_left (by simpa),
      List.getElem_replicate]
  · have := h (j - 24) (by omega)
    rw [show o + 24 + (j - 24) = o + j by omega] at this
    rw [this, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simp [h8]; omega),
      List.getElem_append_right (by simpa using hj24)]
    simp

/-- `vk_to_bytes` writes the header words, then the commitments. -/
theorem vk_to_bytes_spec (log : host_log.HostLog)
    (vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64) :
    ultrahonk_core.vk.vk_to_bytes LH log vk ⦃ b =>
      seg b.val 0 1 = be32 vk.log_circuit_size.val ∧ seg b.val 1 1 = be32 vk.num_public_inputs.val ∧
      seg b.val 2 1 = be32 vk.pub_inputs_offset.val ∧
      ∀ k < 28, seg b.val (3 + 2 * k) 2 = (vk.commitments.val[k]!).val ⦄ := by
  unfold ultrahonk_core.vk.vk_to_bytes ultrahonk_core.vk.vk_to_bytes_loop
  have e8 : ∀ w : ℕ, (be8 w).length = 8 := fun w => by simp [be8]
  dsimp only
  step as ⟨e0, he0⟩
  step as ⟨s0, hs0⟩
  have v0 : s0.val = be8 vk.log_circuit_size.val := by
    rw [hs0, ← Tx.u64_be, ← he0]; simp [Array.to_slice]
  have l0 : s0.length = 8 := by show s0.val.length = 8; rw [v0, e8]
  step with core_put_spec _ 24#usize s0 (by rw [l0]; simp) as ⟨o0, ha0, hk0⟩
  step as ⟨e1, he1⟩
  step as ⟨s1, hs1⟩
  have v1 : s1.val = be8 vk.num_public_inputs.val := by
    rw [hs1, ← Tx.u64_be, ← he1]; simp [Array.to_slice]
  have l1 : s1.length = 8 := by show s1.val.length = 8; rw [v1, e8]
  step with core_put_spec _ 56#usize s1 (by rw [l1]; simp) as ⟨o1, ha1, hk1⟩
  step as ⟨e2, he2⟩
  step as ⟨s2, hs2⟩
  have v2 : s2.val = be8 vk.pub_inputs_offset.val := by
    rw [hs2, ← Tx.u64_be, ← he2]; simp [Array.to_slice]
  have l2 : s2.length = 8 := by show s2.val.length = 8; rw [v2, e8]
  step with core_put_spec _ 88#usize s2 (by rw [l2]; simp) as ⟨o2, ha2, hk2⟩
  rw [v0] at ha0; rw [v1] at ha1; rw [v2] at ha2
  rw [l0] at hk0; rw [l1] at hk1; rw [l2] at hk2
  have hz : ∀ k < 1888, (Array.repeat 1888#usize 0#u8).val[k]! = 0#u8 :=
    fun k hk => Parser.rep_get _ _ hk
  have a0 : At o2.val 0 (be32 vk.log_circuit_size.val) := by
    apply word_at _ _ _ (by scalar_tac)
    · intro j hj
      rw [hk2 _ (by omega), hk1 _ (by omega), hk0 _ (by omega), hz _ (by omega)]
    · exact ha0.keep fun j hj => by
        rw [e8] at hj
        rw [hk2 _ (by omega), hk1 _ (by omega)]
  have a1 : At o2.val 32 (be32 vk.num_public_inputs.val) := by
    apply word_at _ _ _ (by scalar_tac)
    · intro j hj
      rw [hk2 _ (by omega), hk1 _ (by omega), hk0 _ (by omega), hz _ (by omega)]
    · exact ha1.keep fun j hj => by
        rw [e8] at hj
        rw [hk2 _ (by omega)]
  have a2 : At o2.val 64 (be32 vk.pub_inputs_offset.val) := by
    apply word_at _ _ _ (by scalar_tac)
    · intro j hj
      rw [hk2 _ (by omega), hk1 _ (by omega), hk0 _ (by omega), hz _ (by omega)]
    · exact ha2
  apply loop.spec_decr_nat (measure := fun (st : Array U8 1888#usize × Usize) => 28 - st.2.val)
    (inv := fun (st : Array U8 1888#usize × Usize) => st.2.val ≤ 28 ∧
      At st.1.val 0 (be32 vk.log_circuit_size.val) ∧
      At st.1.val 32 (be32 vk.num_public_inputs.val) ∧
      At st.1.val 64 (be32 vk.pub_inputs_offset.val) ∧
      ∀ k < st.2.val, At st.1.val (32 * (3 + 2 * k)) (vk.commitments.val[k]!).val)
  · rintro ⟨out, i⟩ ⟨hi, h0, h1, h2, hp⟩
    unfold ultrahonk_core.vk.vk_to_bytes_loop.body
    dsimp only at hi h0 h1 h2 hp ⊢
    simp only [ultrahonk_core.types.NUMBER_OF_PRECOMPUTED_ENTITIES,
      ultrahonk_core.types.GROUP_ELEMENT_SIZE, ultrahonk_core.vk.HEADER_BYTES,
      host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.point_bytes, bind_ok]
    split
    · have hi28 : i.val < 28 := by scalar_tac
      step as ⟨q, hq⟩
      step as ⟨at', hat⟩
      step as ⟨p, hpv⟩
      step as ⟨s, hs⟩
      have ls : s.length = 64 := by scalar_tac
      have vs : s.val = (vk.commitments.val[i.val]!).val := by
        rw [hs, getElem!_pos _ _ (by scalar_tac), ← hpv]; simp [Array.to_slice]
      have hav : at'.val = 32 * (3 + 2 * i.val) := by scalar_tac
      step with core_put_spec _ _ s (by rw [ls, hav]; omega) as ⟨out1, hw, hk⟩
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

/-- `be_words` of a word starts with its number modulo `2^64`. -/
theorem low_word_spec (w : Array U8 32#usize) :
    ultrahonk_core.field.be_words w ⦃ a =>
      (a.val[0]!).val = Consistency.Core.beNum w % 2^64 ⦄ := by
  apply spec_mono (Sumcheck.be_words_spec w)
  intro a ha
  have h0 := ha 0 (by omega)
  have b0 := Parser.beWord_lt w 0
  have hn : Consistency.Core.beNum w = Sumcheck.beWord w 0 + Sumcheck.beWord w 1 * 2^64
      + Sumcheck.beWord w 2 * 2^128 + Sumcheck.beWord w 3 * 2^192 := rfl
  rw [hn, h0]
  omega

/-- The core's `load_vk_unchecked` reads the lowest 64 bits of each header word, then the
commitments. -/
theorem core_unchecked_spec (log : host_log.HostLog) (inf : host_log.Bytes64)
    (d : Array U8 1888#usize) :
    ultrahonk_core.vk.load_vk_unchecked LH log inf d ⦃ vk =>
      vk.log_circuit_size.val = numAt d.val 0 % 2^64 ∧
      vk.num_public_inputs.val = numAt d.val 1 % 2^64 ∧
      vk.pub_inputs_offset.val = numAt d.val 2 % 2^64 ∧
      ∀ k < 28, (vk.commitments.val[k]!).val = seg d.val (3 + 2 * k) 2 ⦄ := by
  unfold ultrahonk_core.vk.load_vk_unchecked ultrahonk_core.vk.load_vk_unchecked_loop
  have hd : d.val.length = 1888 := by simp
  have hs : ∀ s : Slice U8, s = d.to_slice → s.val = d.val ∧ s.length = 1888 := by
    rintro s rfl
    have : d.to_slice.val = d.val := by simp [Array.to_slice]
    exact ⟨this, by show d.to_slice.val.length = _; rw [this, hd]⟩
  step as ⟨s0, hs0⟩
  obtain ⟨e0, l0⟩ := hs s0 hs0
  step with Parser.word_spec { pos := 0#usize } s0 0 (by simp) (by omega) as ⟨w0, r0, hw0, hp0⟩
  step with low_word_spec w0 as ⟨x0, hx0⟩
  step as ⟨n0, hn0⟩
  step as ⟨s1, hs1⟩
  obtain ⟨e1, l1⟩ := hs s1 hs1
  step with Parser.word_spec r0 s1 1 hp0 (by omega) as ⟨w1, r1, hw1, hp1⟩
  step with low_word_spec w1 as ⟨x1, hx1⟩
  step as ⟨n1, hn1⟩
  step as ⟨s2, hs2⟩
  obtain ⟨e2, l2⟩ := hs s2 hs2
  step with Parser.word_spec r1 s2 2 hp1 (by omega) as ⟨w2, r2, hw2, hp2⟩
  step with low_word_spec w2 as ⟨x2, hx2⟩
  step as ⟨n2, hn2⟩
  rw [e0] at hw0; rw [e1] at hw1; rw [e2] at hw2
  rw [Parser.beNum_of_seg d.val 0 w0 hw0 (by omega), getElem!_pos _ _ (by simp)] at hx0
  rw [Parser.beNum_of_seg d.val 1 w1 hw1 (by omega), getElem!_pos _ _ (by simp)] at hx1
  rw [Parser.beNum_of_seg d.val 2 w2 hw2 (by omega), getElem!_pos _ _ (by simp)] at hx2
  simp only [host_log.Bytes64.Insts.CoreCloneClone.clone, bind_ok]
  apply spec_bind (Pₘ := fun (cs : Array host_log.Bytes64 28#usize) =>
    ∀ k < 28, (cs.val[k]!).val = seg d.val (3 + 2 * k) 2)
  · apply loop.spec_decr_nat
      (measure := fun (st : Array host_log.Bytes64 28#usize × Usize) => 28 - st.2.val)
      (inv := fun st => st.2.val ≤ 28 ∧
        ∀ k < st.2.val, (st.1.val[k]!).val = seg d.val (3 + 2 * k) 2)
    · rintro ⟨cs, i⟩ ⟨hi, hc⟩
      unfold ultrahonk_core.vk.load_vk_unchecked_loop.body
      dsimp only at hi hc ⊢
      simp only [ultrahonk_core.types.NUMBER_OF_PRECOMPUTED_ENTITIES,
        ultrahonk_core.types.GROUP_ELEMENT_SIZE, ultrahonk_core.vk.HEADER_BYTES,
        host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.point_from_bytes, bind_ok]
      split
      · have hi28 : i.val < 28 := by scalar_tac
        step as ⟨q, hq⟩
        step as ⟨a, ha⟩
        step as ⟨b, hb⟩
        step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s, hsv, hsl⟩
        have hlen : s.len = 64#usize := by
          apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; scalar_tac
        rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hlen]
        simp only [bind_ok, core.result.Result.unwrap]
        step as ⟨cs1, hcs1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        rw [hcs1]
        by_cases hki : k = i.val
        · subst hki
          rw [get_set_eq _ _ _ (by scalar_tac), Array.from_val, hsv]
          simp only [seg, List.slice]
          rw [(hs _ rfl).1]
          congr 1 <;> [omega; (congr 1; omega)]
        · rw [get_set_ne _ _ _ _ hki]; exact hc k (by omega)
      · have : i.val = 28 := by scalar_tac
        simp only [spec_ok]
        rw [this] at hc; exact hc
    · exact ⟨by simp, fun k hk => by simp at hk⟩
  · intro cs hcs
    simp only [spec_ok]
    exact ⟨by rw [hn0]; exact hx0, by rw [hn1]; exact hx1, by rw [hn2]; exact hx2, hcs⟩

/-- `reload_vk` of `store_vk` holds the fields of the key and a hash of the same value. Neither
takes or returns a changed log: they make no call. -/
theorem core_reload_store_spec (log : host_log.HostLog) (inf : host_log.Bytes64)
    (vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64) (h : Array U32 9#usize)
    (x : Sumcheck.F) (hx : FV h x) :
    ultrahonk_core.vk.store_vk LH log vk h ⦃ st =>
      ultrahonk_core.vk.reload_vk LH log inf st ⦃ w h' =>
        w.log_circuit_size = vk.log_circuit_size ∧
        w.num_public_inputs = vk.num_public_inputs ∧
        w.pub_inputs_offset = vk.pub_inputs_offset ∧
        (∀ k < 28, (w.commitments.val[k]!).val = (vk.commitments.val[k]!).val) ∧
        FV h' x ⦄ ⦄ := by
  unfold ultrahonk_core.vk.store_vk
  step with vk_to_bytes_spec log vk as ⟨b, hb0, hb1, hb2, hbp⟩
  step with Tx.to_bytes_spec h x hx as ⟨a, ha⟩
  unfold ultrahonk_core.vk.reload_vk
  have hbl : b.val.length = 1888 := by simp
  step with core_unchecked_spec log inf b as ⟨k, hk0, hk1, hk2, hkp⟩
  step with PublicInputs.from_array_v a as ⟨f, hf⟩
  have b0 : vk.log_circuit_size.val < 2^64 := by scalar_tac
  have b1 : vk.num_public_inputs.val < 2^64 := by scalar_tac
  have b2 : vk.pub_inputs_offset.val < 2^64 := by scalar_tac
  rw [numAt_be32 _ _ _ (by omega) (by omega) hb0, Nat.mod_eq_of_lt b0] at hk0
  rw [numAt_be32 _ _ _ (by omega) (by omega) hb1, Nat.mod_eq_of_lt b1] at hk1
  rw [numAt_be32 _ _ _ (by omega) (by omega) hb2, Nat.mod_eq_of_lt b2] at hk2
  refine ⟨UScalar.eq_of_val_eq hk0, UScalar.eq_of_val_eq hk1, UScalar.eq_of_val_eq hk2,
    fun j hj => by rw [hkp j hj, hbp j hj], ?_⟩
  have hxr : x.val < 2^256 := by have := ZMod.val_lt x; have := Library.r_lt; omega
  rw [beNum_be32 a _ hxr ha, ZMod.natCast_zmod_val] at hf
  exact hf

/-- The key path of the optimised contract, from any log: loading, storing and reloading a key
gives what `load_vk_spec` says of loading alone. -/
theorem stored_key_spec (log : host_log.HostLog) (pf : Slice U8)
    (hc : log.calls.val.length < Usize.max) (hd : log.digests_used.val < Usize.max) :
    verify_checks.stored_key log pf ⦃ res log' =>
      match res with
      | .Ok (vk, h) => vkErr log.bad pf.val = none ∧ CoreVk pf.val vk ∧
          FV h (Consistency.Core.beNum (dig log.answers.digests log.digests_used.val) : Sumcheck.F) ∧
          Hashed log log' pf.val
      | .Err e => vkErr log.bad pf.val = some e ∧ log' = log ⦄ := by
  unfold verify_checks.stored_key
  step with load_vk_spec log _ pf hc hd as ⟨res, log1, hres⟩
  rcases res with ⟨vk, h⟩ | e
  swap
  · ques
    exact hres
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  obtain ⟨hn, ⟨h1, h2, h3, h4⟩, hf, hh⟩ := hres
  step with core_reload_store_spec log1 (Array.repeat 64#usize 0#u8) vk h _ hf as ⟨st, hst⟩
  apply spec_bind hst
  rintro ⟨w, h'⟩ hg
  simp only [uncurry'] at hg
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  simp only [spec_ok, uncurry']
  exact ⟨hn, ⟨by rw [g1]; exact h1, by rw [g2]; exact h2, by rw [g3]; exact h3,
    fun k hk => (g4 k hk).trans (h4 k hk)⟩, g5, hh⟩

/-- The key stage of the whole verifier, from two logs that differ at most in their hints. The
core loads, stores and reloads the key, as the optimised contract does, and develop's `new` loads
it. The logs still differ at most in their hints, which neither side touches. Both sides give the
same error, or both give the fields of the key and a hash of the same value. -/
theorem key_stage (l1 l2 : host_log.HostLog) (hl : SameLog l1 l2) (pf : Slice U8)
    (hc : l1.calls.val.length < Usize.max) (hd : l1.digests_used.val < Usize.max) :
    verify_checks.stored_key l1 pf ⦃ ours log1 =>
      reference_vk.new l2 pf ⦃ theirs log2 =>
        SameLog log1 log2 ∧ log1.hints = l1.hints ∧ log2.hints = l2.hints ∧
        match ours, theirs with
        | .Ok (vk, h), .Ok v => Hashed l1 log1 pf.val ∧ CoreVk pf.val vk ∧ RefVk pf.val v.vk ∧
            HdrOk pf.val ∧ FV h (u256 v.vk_hash : Sumcheck.F) ∧ u256 v.vk_hash < r
        | .Err e, .Err e' => log1 = l1 ∧ e = toVE e'
        | _, _ => False ⦄ ⦄ := by
  have hc' : l2.calls.val.length < Usize.max := by rw [hl]; exact hc
  have hd' : l2.digests_used.val < Usize.max := by rw [hl]; exact hd
  apply spec_mono (stored_key_spec l1 pf hc hd)
  rintro ⟨a, log1⟩ ha
  apply spec_mono (new_spec l2 pf hc' hd')
  rintro ⟨b, log2⟩ hb
  have hbad : l2.bad = l1.bad := by rw [hl]
  have hans : l2.answers = l1.answers := by rw [hl]
  have hdu : l2.digests_used = l1.digests_used := by rw [hl]
  simp only [uncurry'] at ha hb ⊢
  rw [hbad, hans, hdu] at hb
  rcases a with ⟨vk, h⟩ | e <;> rcases b with v | e'
  · obtain ⟨hn, ho, hf, hh⟩ := ha
    obtain ⟨-, ht, hu, hh'⟩ := hb
    refine ⟨hh.same hl hh', hh.2.2.2.2.1, hh'.2.2.2.2.1, hh, ho, ht, hdrOk_of_none hn, ?_,
      by rw [hu]; exact Claims.lt_r_of_mod _⟩
    rw [hu, Sumcheck.cast_mod]; exact hf
  · rw [hb.1] at ha; simp at ha
  · rw [ha.1] at hb; simp at hb
  · obtain ⟨he, rfl⟩ := ha
    obtain ⟨he', rfl⟩ := hb
    rw [he'] at he
    exact ⟨hl, rfl, rfl, rfl, (Option.some.inj he).symm⟩

end Vk
