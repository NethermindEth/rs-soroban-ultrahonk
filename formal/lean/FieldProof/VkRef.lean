import FieldProof.VkCore
/-! Specs of develop's key loading in `src/reference_vk.rs`, against the model of `VkCore`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Vk

open Parser (Pts Z64 numAt)
open Tx (seg dig)
open PublicInputs (bytes beAcc beAcc_32)

/-- The reference key `vk` holds the fields of `pf`. -/
def RefVk (pf : List U8) (vk : reference_shplemini.VerificationKey) : Prop :=
  Fields pf vk.log_circuit_size vk.num_public_inputs vk.pub_inputs_offset
    fun k => (vk.commitments.val[k]!).val

/-- The core variant of a reference error. -/
def toVE : reference_vk.VkLoadError → VE
  | .InvalidLength => .InvalidLength
  | .InvalidParameters => .InvalidParameters
  | .InvalidPoint => .InvalidPoint

/-- `low_u64 w` is the lowest 64 bits of the number of `w`. -/
theorem low_u64_spec (w : Array U8 32#usize) :
    reference_vk.low_u64 w ⦃ v => v.val = Consistency.Core.beNum w % 2^64 ⦄ := by
  unfold reference_vk.low_u64
  step with Tx.be_number_spec w as ⟨u, hu⟩
  step with Tx.uint_to_words_spec u as ⟨a, ha⟩
  step as ⟨v, hv⟩
  have h0 := ha 0 (by omega)
  rw [getElem!_pos _ _ (by scalar_tac)] at h0
  have hW : Library.W u.limbs 0 = v.val := by rw [hv, h0]; rfl
  have hw := Library.words_of_u256 u
  rw [hW] at hw
  have : v.val < 2^64 := by scalar_tac
  omega

/-- The first 24 bytes of `w` are zero exactly when its number is below `2^64`. -/
theorem zeros_iff (w : Array U8 32#usize) :
    (∀ j < 24, w.val[j]! = 0#u8) ↔ Consistency.Core.beNum w < 2^64 := by
  have hb : ∀ k, bytes w k < 256 := fun k => by unfold bytes; scalar_tac
  rw [← beAcc_32]
  constructor
  · intro h
    have := Tx.beAcc_lt_zero (bytes w) hb 24 (fun k hk => by unfold bytes; rw [h k hk]; rfl) 32
      (by omega)
    norm_num at this ⊢
    exact this
  · intro h j hj
    have e := Tx.beAcc_byte (bytes w) hb 32 j (by omega)
    have hp : (2 : ℕ)^64 ≤ 256 ^ (32 - 1 - j) := by
      rw [show (2 : ℕ)^64 = 256^8 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (by omega)] at e
    apply UScalar.eq_of_val_eq
    unfold bytes at e
    rw [← e]; rfl

/-- The reference `header_word`: the number of `w` when it fits 64 bits. -/
theorem ref_header_word_spec (w : Array U8 32#usize) :
    reference_vk.header_word w ⦃ res =>
      match res with
      | .Ok v => v.val = Consistency.Core.beNum w ∧ Consistency.Core.beNum w < 2^64
      | .Err e => e = .InvalidParameters ∧ ¬ Consistency.Core.beNum w < 2^64 ⦄ := by
  unfold reference_vk.header_word
  step with Parser.any_nonzero_spec w 24#usize (by simp) as ⟨b, hb⟩
  have hz := zeros_iff w
  have hb' : b = false ↔ Consistency.Core.beNum w < 2^64 := by rw [hb, ← hz]
  split
  · simp only [spec_ok]; simp_all
  · have hlt := hb'.mp (by simp_all)
    step with low_u64_spec w as ⟨v, hv⟩
    exact ⟨by rw [hv, Nat.mod_eq_of_lt hlt], hlt⟩

/-- `contains_infinity` finds a point at infinity among the first ten. -/
theorem contains_infinity_spec (ps : Array (Array U8 64#usize) 28#usize) :
    reference_vk.contains_infinity ps ⦃ b =>
      (b = false ↔ ∀ k < 10, (ps.val[k]!).val ≠ Z64) ⦄ := by
  unfold reference_vk.contains_infinity reference_vk.contains_infinity_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 10 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 10 ∧ ∀ k < i.val, (ps.val[k]!).val ≠ Z64)
  · rintro i ⟨hi, hz⟩
    unfold reference_vk.contains_infinity_loop.body
    simp only [reference_vk.SIGMA1_TO_LAGRANGE_LAST]
    split
    · have hi10 : i.val < 10 := by scalar_tac
      step as ⟨p, hp⟩
      have hp' : p = ps.val[i.val]! := by rw [hp, getElem!_pos]
      step with Parser.ref_is_infinity_spec p as ⟨b, hb⟩
      split
      · simp only [spec_ok, Bool.true_eq_false, false_iff]
        intro h
        exact h i.val hi10 (by rw [← hp']; exact hb.mp (by assumption))
      · step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki; rw [← hp']; intro h; simp_all
        · exact hz k (by omega)
    · have : i.val = 10 := by scalar_tac
      simp only [spec_ok, true_iff]
      rw [this] at hz; exact hz
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `load_vk_from_bytes` rejects with the first check that fails, and otherwise returns the
fields. -/
theorem ref_load_spec (log : host_log.HostLog) (pf : Slice U8) :
    reference_vk.load_vk_from_bytes LR log pf ⦃ res =>
      match res with
      | .Ok vk => vkErr log.bad pf.val = none ∧ RefVk pf.val vk
      | .Err e => vkErr log.bad pf.val = some (toVE e) ⦄ := by
  unfold reference_vk.load_vk_from_bytes
  have hpl : pf.val.length = pf.length := rfl
  dsimp only
  split
  · rename_i hne
    simp only [spec_ok]
    apply vkErr_len
    simp only [reference_vk.VK_BYTES, bne_iff_ne, ne_eq] at hne
    intro h
    exact hne (by scalar_tac)
  rename_i hne
  have hl : pf.length = 1888 := by
    simp only [reference_vk.VK_BYTES, bne_iff_ne, ne_eq, not_not] at hne
    scalar_tac
  step with Parser.ref_word_spec { pos := 0#usize } pf 0 (by simp) (by omega) as ⟨w0, r0, hw0, hp0⟩
  step with ref_header_word_spec w0 as ⟨x0, hx0⟩
  rw [Parser.beNum_of_seg pf.val 0 w0 hw0 (by omega)] at hx0
  rcases x0 with v0 | e
  swap
  · obtain ⟨rfl, hn⟩ := hx0
    ques
    exact vkErr_hdr hl fun h => hn h.1
  obtain ⟨hv0, hb0⟩ := hx0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with Parser.ref_word_spec r0 pf 1 hp0 (by omega) as ⟨w1, r1, hw1, hp1⟩
  step with ref_header_word_spec w1 as ⟨x1, hx1⟩
  rw [Parser.beNum_of_seg pf.val 1 w1 hw1 (by omega)] at hx1
  rcases x1 with v1 | e
  swap
  · obtain ⟨rfl, hn⟩ := hx1
    ques
    exact vkErr_hdr hl fun h => hn h.2.1
  obtain ⟨hv1, hb1⟩ := hx1
  simp only [bind_ok]
  step with Parser.ref_word_spec r1 pf 2 hp1 (by omega) as ⟨w2, r2, hw2, hp2⟩
  step with ref_header_word_spec w2 as ⟨x2, hx2⟩
  rw [Parser.beNum_of_seg pf.val 2 w2 hw2 (by omega)] at hx2
  rcases x2 with v2 | e
  swap
  · obtain ⟨rfl, hn⟩ := hx2
    ques
    exact vkErr_hdr hl fun h => hn h.2.2.1
  obtain ⟨hv2, hb2⟩ := hx2
  simp only [bind_ok]
  split
  · rename_i h0
    simp only [spec_ok]
    apply vkErr_hdr hl
    rintro ⟨_, _, _, h, _⟩
    rw [← hv0, h0] at h
    simp at h
  rename_i h0
  have h0' : 1 ≤ numAt pf.val 0 := by
    rw [← hv0]
    rcases Nat.eq_zero_or_pos v0.val with h | h
    · exact absurd (UScalar.eq_of_val_eq (by rw [h]; rfl)) h0
    · exact h
  step as ⟨c25, hc25⟩
  have hc25 : c25.val = 25 := by simp [hc25, reference_transcript.CONST_PROOF_SIZE_LOG_N]
  split
  · rename_i h
    simp only [spec_ok]
    apply vkErr_hdr hl
    rintro ⟨_, _, _, _, h', _⟩
    scalar_tac
  rename_i h25
  step as ⟨c8, hc8⟩
  have hc8 : c8.val = 8 := by simp [hc8, reference_transcript.PAIRING_POINTS_SIZE]
  split
  · rename_i h
    simp only [spec_ok]
    apply vkErr_hdr hl
    rintro ⟨_, _, _, _, _, h', _⟩
    scalar_tac
  rename_i h8
  split
  · rename_i h
    simp only [spec_ok]
    apply vkErr_hdr hl
    rintro ⟨_, _, _, _, _, _, h'⟩
    simp only [bne_iff_ne, ne_eq] at h
    exact h (by scalar_tac)
  rename_i h5
  have h5' : numAt pf.val 2 = 5 := by
    simp only [bne_iff_ne, ne_eq, not_not] at h5
    rw [← hv2, h5]; scalar_tac
  have hHdr : HdrOk pf.val := ⟨hb0, hb1, hb2, h0', by scalar_tac, by scalar_tac, h5'⟩
  have hN : reference_shplemini.NUMBER_OF_PRECOMPUTED_ENTITIES.val = 28 := by
    simp [reference_shplemini.NUMBER_OF_PRECOMPUTED_ENTITIES]
  step with Parser.read_points_spec (N := 28#usize) log r2 pf _
    reference_shplemini.NUMBER_OF_PRECOMPUTED_ENTITIES 3 (by simp [hN]) hp2 (by omega)
    as ⟨res, r3, cs, hres⟩
  simp only [hN] at hres
  rcases res with u | e
  swap
  · simp only [spec_ok]
    exact vkErr_pts hl hHdr fun h => hres.2 (by simpa using h.1)
  obtain ⟨hpts, -, hcs, -⟩ := hres
  dsimp only
  step with contains_infinity_spec cs as ⟨b, hb⟩
  have hb' : b = false ↔ ∀ k < 10, seg pf.val (3 + 2 * k) 2 ≠ Z64 := by
    rw [hb]
    exact forall₂_congr fun k hk => by rw [hcs k (by omega)]
  split
  · simp only [spec_ok]
    exact vkErr_pts hl hHdr fun h => by simp_all [hb'.mpr h.2]
  · simp only [spec_ok]
    refine ⟨vkErr_none hl hHdr ⟨hpts, hb'.mp (by simp_all)⟩, hv0, hv1, hv2, hcs⟩

/-- `new` is `load_vk_from_bytes`, then one hash of the key when it is accepted. -/
theorem new_spec (log : host_log.HostLog) (pf : Slice U8)
    (hc : log.calls.val.length < Usize.max) (hd : log.digests_used.val < Usize.max) :
    reference_vk.new log pf ⦃ res log' =>
      match res with
      | .Ok v => vkErr log.bad pf.val = none ∧ RefVk pf.val v.vk ∧
          u256 v.vk_hash =
            Consistency.Core.beNum (dig log.answers.digests log.digests_used.val) % r ∧
          Hashed log log' pf.val
      | .Err e => vkErr log.bad pf.val = some (toVE e) ∧ log' = log ⦄ := by
  unfold reference_vk.new
  step with ref_load_spec log pf as ⟨res, hres⟩
  rcases res with vk | e
  swap
  · ques
    exact ⟨hres, trivial⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with keccak_spec log pf hc hd as ⟨d, log1, hdg, hh⟩
  step with Tx.decode_spec d as ⟨u, hu⟩
  rw [hdg] at hu
  exact ⟨hres.1, hres.2, hu, hh⟩

end Vk
