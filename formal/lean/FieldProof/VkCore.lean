import FieldProof.VkHost
/-! The model of the checks on a key, and specs of `ultrahonk_core::vk` against it. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Vk

open Parser (Pts Z64 numAt)
open Tx (seg dig)
open Rel.Core (FV)

abbrev VE := ultrahonk_core.vk.VkError

/-- The three header words fit 64 bits and are in range. -/
def HdrOk (pf : List U8) : Prop :=
  numAt pf 0 < 2^64 ∧ numAt pf 1 < 2^64 ∧ numAt pf 2 < 2^64 ∧
    1 ≤ numAt pf 0 ∧ numAt pf 0 ≤ 25 ∧ 8 ≤ numAt pf 1 ∧ numAt pf 2 = 5

/-- The host accepts the 28 commitments, and the first ten are not at infinity. -/
def PtsOk (bad : Slice (Array U8 64#usize)) (pf : List U8) : Prop :=
  Pts bad pf 3 28 ∧ ∀ k < 10, seg pf (3 + 2 * k) 2 ≠ Z64

open Classical in
/-- The first check on the key `pf` that fails, or `none`. -/
noncomputable def vkErr (bad : Slice (Array U8 64#usize)) (pf : List U8) : Option VE :=
  if pf.length ≠ 1888 then some .InvalidLength
  else if ¬ HdrOk pf then some .InvalidParameters
  else if ¬ PtsOk bad pf then some .InvalidPoint
  else none

/-- The fields of the key `pf`, where commitment `k` holds the bytes `c k`. -/
def Fields (pf : List U8) (n p o : U64) (c : ℕ → List U8) : Prop :=
  n.val = numAt pf 0 ∧ p.val = numAt pf 1 ∧ o.val = numAt pf 2 ∧
    ∀ k < 28, c k = seg pf (3 + 2 * k) 2

/-- The core key `vk` holds the fields of `pf`. -/
def CoreVk (pf : List U8) (vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64) : Prop :=
  Fields pf vk.log_circuit_size vk.num_public_inputs vk.pub_inputs_offset
    fun k => (vk.commitments.val[k]! : Array U8 64#usize).val

/-- The core's `header_word`: the number of `w` when it fits 64 bits. -/
theorem header_word_spec (w : Array U8 32#usize) :
    ultrahonk_core.vk.header_word w ⦃ res =>
      match res with
      | .Ok v => v.val = Consistency.Core.beNum w ∧ Consistency.Core.beNum w < 2^64
      | .Err e => e = .InvalidParameters ∧ ¬ Consistency.Core.beNum w < 2^64 ⦄ := by
  unfold ultrahonk_core.vk.header_word
  step with Sumcheck.be_words_spec w as ⟨a, ha⟩
  have h0 := ha 0 (by omega); have h1 := ha 1 (by omega)
  have h2 := ha 2 (by omega); have h3 := ha 3 (by omega)
  have b0 := Parser.beWord_lt w 0
  have hn : Consistency.Core.beNum w = Sumcheck.beWord w 0 + Sumcheck.beWord w 1 * 2^64
      + Sumcheck.beWord w 2 * 2^128 + Sumcheck.beWord w 3 * 2^192 := rfl
  rw [hn]
  step as ⟨x1, hx1⟩
  rw [getElem!_pos _ _ (by scalar_tac)] at h1
  rw [← hx1] at h1
  split
  · rename_i hne
    have : x1.val ≠ 0 := by simpa using hne
    simp only [spec_ok]
    exact ⟨trivial, by omega⟩
  rename_i e1
  have e1 : x1.val = 0 := by simpa using e1
  step as ⟨x2, hx2⟩
  rw [getElem!_pos _ _ (by scalar_tac)] at h2
  rw [← hx2] at h2
  split
  · rename_i hne
    have : x2.val ≠ 0 := by simpa using hne
    simp only [spec_ok]
    exact ⟨trivial, by omega⟩
  rename_i e2
  have e2 : x2.val = 0 := by simpa using e2
  step as ⟨x3, hx3⟩
  rw [getElem!_pos _ _ (by scalar_tac)] at h3
  rw [← hx3] at h3
  split
  · rename_i hne
    have : x3.val ≠ 0 := by simpa using hne
    simp only [spec_ok]
    exact ⟨trivial, by omega⟩
  rename_i e3
  have e3 : x3.val = 0 := by simpa using e3
  step as ⟨x0, hx0⟩
  rw [getElem!_pos _ _ (by scalar_tac)] at h0
  rw [← hx0] at h0
  constructor <;> omega

/-- `any_at_infinity` finds a point at infinity among the first `count`. -/
theorem any_at_infinity_spec (log : host_log.HostLog)
    (ps : Array host_log.Bytes64 28#usize) (count : Usize) (hc : count.val ≤ 28) :
    ultrahonk_core.vk.any_at_infinity LC log ps count ⦃ b =>
      (b = false ↔ ∀ k < count.val, (ps.val[k]! : Array U8 64#usize).val ≠ Z64) ⦄ := by
  unfold ultrahonk_core.vk.any_at_infinity ultrahonk_core.vk.any_at_infinity_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => count.val - i.val)
    (inv := fun (i : Usize) => i.val ≤ count.val ∧
      ∀ k < i.val, (ps.val[k]! : Array U8 64#usize).val ≠ Z64)
  · rintro i ⟨hi, hz⟩
    unfold ultrahonk_core.vk.any_at_infinity_loop.body
    split
    · step as ⟨p, hp⟩
      have hp' : p = ps.val[i.val]! := by rw [hp, getElem!_pos]
      step with Parser.host_inf_spec log p as ⟨b, hb⟩
      split
      · simp only [spec_ok, Bool.true_eq_false, false_iff]
        intro h
        exact h i.val (by scalar_tac) (by rw [← hp']; exact hb.mp (by assumption))
      · step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki; rw [← hp']; intro h; simp_all
        · exact hz k (by omega)
    · have : i.val = count.val := by scalar_tac
      simp only [spec_ok, true_iff]
      rw [this] at hz; exact hz
  · exact ⟨by simp, fun k hk => by simp at hk⟩

section
variable {bad : Slice (Array U8 64#usize)} {pf : List U8}

theorem vkErr_len (h : pf.length ≠ 1888) : vkErr bad pf = some .InvalidLength := by
  simp [vkErr, h]

theorem vkErr_hdr (h : pf.length = 1888) (h1 : ¬ HdrOk pf) :
    vkErr bad pf = some .InvalidParameters := by
  simp [vkErr, h, h1]

theorem vkErr_pts (h : pf.length = 1888) (h1 : HdrOk pf) (h2 : ¬ PtsOk bad pf) :
    vkErr bad pf = some .InvalidPoint := by
  simp [vkErr, h, h1, h2]

theorem vkErr_none (h : pf.length = 1888) (h1 : HdrOk pf) (h2 : PtsOk bad pf) :
    vkErr bad pf = none := by
  simp [vkErr, h, h1, h2]

theorem hdrOk_of_none (h : vkErr bad pf = none) : HdrOk pf := by
  by_contra h1
  by_cases hl : pf.length = 1888
  · rw [vkErr_hdr hl h1] at h; simp at h
  · rw [vkErr_len hl] at h; simp at h

end

/-- Reduces a `?` and the functions around it. -/
macro "ques" : tactic => `(tactic| simp only [core.result.Result.Insts.CoreOpsTry.branch,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
  core.convert.FromSame.from, bind_ok, bind_tc_ok, WP.spec_ok, uncurry'])

theorem never_at_infinity_spec : ultrahonk_core.vk.NEVER_AT_INFINITY ⦃ i => i.val = 10 ⦄ := by
  unfold ultrahonk_core.vk.NEVER_AT_INFINITY
  step with Rel.Core.index_v as ⟨i, hi, _⟩
  have hi : i.val = 9 := hi
  step as ⟨j, hj⟩
  rw [hj, hi]

/-- `parse_vk` rejects with the first check that fails, and otherwise returns the fields. -/
theorem parse_vk_spec (log : host_log.HostLog) (inf : host_log.Bytes64) (pf : Slice U8) :
    ultrahonk_core.vk.parse_vk LC log inf pf ⦃ res =>
      match res with
      | .Ok vk => vkErr log.bad pf.val = none ∧ CoreVk pf.val vk
      | .Err e => vkErr log.bad pf.val = some e ⦄ := by
  unfold ultrahonk_core.vk.parse_vk
  have hpl : pf.val.length = pf.length := rfl
  dsimp only
  split
  · rename_i hne
    simp only [spec_ok]
    apply vkErr_len
    simp only [ultrahonk_core.vk.VK_BYTES, bne_iff_ne, ne_eq] at hne
    intro h
    exact hne (by scalar_tac)
  rename_i hne
  have hl : pf.length = 1888 := by
    simp only [ultrahonk_core.vk.VK_BYTES, bne_iff_ne, ne_eq, not_not] at hne
    scalar_tac
  step with Parser.word_spec { pos := 0#usize } pf 0 (by simp) (by omega) as ⟨w0, r0, hw0, hp0⟩
  step with header_word_spec w0 as ⟨x0, hx0⟩
  rw [Parser.beNum_of_seg pf.val 0 w0 hw0 (by omega)] at hx0
  rcases x0 with v0 | e
  swap
  · obtain ⟨rfl, hn⟩ := hx0
    ques
    exact vkErr_hdr hl fun h => hn h.1
  obtain ⟨hv0, hb0⟩ := hx0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with Parser.word_spec r0 pf 1 hp0 (by omega) as ⟨w1, r1, hw1, hp1⟩
  step with header_word_spec w1 as ⟨x1, hx1⟩
  rw [Parser.beNum_of_seg pf.val 1 w1 hw1 (by omega)] at hx1
  rcases x1 with v1 | e
  swap
  · obtain ⟨rfl, hn⟩ := hx1
    ques
    exact vkErr_hdr hl fun h => hn h.2.1
  obtain ⟨hv1, hb1⟩ := hx1
  simp only [bind_ok]
  step with Parser.word_spec r1 pf 2 hp1 (by omega) as ⟨w2, r2, hw2, hp2⟩
  step with header_word_spec w2 as ⟨x2, hx2⟩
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
  have hc25 : c25.val = 25 := by simp [hc25, ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N]
  split
  · rename_i h
    simp only [spec_ok]
    apply vkErr_hdr hl
    rintro ⟨_, _, _, _, h', _⟩
    scalar_tac
  rename_i h25
  step as ⟨c8, hc8⟩
  have hc8 : c8.val = 8 := by simp [hc8, ultrahonk_core.types.PAIRING_POINTS_SIZE]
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
    simp only [ultrahonk_core.vk.PUB_INPUTS_OFFSET, bne_iff_ne, ne_eq] at h
    exact h (by scalar_tac)
  rename_i h5
  have h5' : numAt pf.val 2 = 5 := by
    simp only [ultrahonk_core.vk.PUB_INPUTS_OFFSET, bne_iff_ne, ne_eq, not_not] at h5
    rw [← hv2, h5]; scalar_tac
  have hHdr : HdrOk pf.val := ⟨hb0, hb1, hb2, h0', by scalar_tac, by scalar_tac, h5'⟩
  simp only [host_log.Bytes64.Insts.CoreCloneClone.clone, bind_ok]
  have hN : ultrahonk_core.types.NUMBER_OF_PRECOMPUTED_ENTITIES.val = 28 := by
    simp [ultrahonk_core.types.NUMBER_OF_PRECOMPUTED_ENTITIES]
  step with Parser.points_spec (N := 28#usize) log r2 pf _
    ultrahonk_core.types.NUMBER_OF_PRECOMPUTED_ENTITIES 3 (by simp [hN]) hp2 (by omega)
    as ⟨res, r3, cs, hres⟩
  simp only [hN] at hres
  rcases res with u | e
  swap
  · simp only [spec_ok]
    exact vkErr_pts hl hHdr fun h => hres.2 (by simpa using h.1)
  obtain ⟨hpts, -, hcs, -⟩ := hres
  step with never_at_infinity_spec as ⟨ten, hten⟩
  step with any_at_infinity_spec log cs ten (by omega) as ⟨b, hb⟩
  rw [hten] at hb
  have hb' : b = false ↔ ∀ k < 10, seg pf.val (3 + 2 * k) 2 ≠ Z64 := by
    rw [hb]
    exact forall₂_congr fun k hk => by rw [hcs k (by omega)]
  split
  · simp only [spec_ok]
    exact vkErr_pts hl hHdr fun h => by simp_all [hb'.mpr h.2]
  · simp only [spec_ok]
    refine ⟨vkErr_none hl hHdr ⟨hpts, hb'.mp (by simp_all)⟩, hv0, hv1, hv2, hcs⟩

/-- `load_vk` is `parse_vk`, then one hash of the key when it is accepted. -/
theorem load_vk_spec (log : host_log.HostLog) (inf : host_log.Bytes64) (pf : Slice U8)
    (hc : log.calls.val.length < Usize.max) (hd : log.digests_used.val < Usize.max) :
    ultrahonk_core.vk.load_vk host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64 log inf pf
      ⦃ res log' =>
      match res with
      | .Ok (vk, h) => vkErr log.bad pf.val = none ∧ CoreVk pf.val vk ∧
          FV h (Consistency.Core.beNum (dig log.answers.digests log.digests_used.val) : Sumcheck.F) ∧
          Hashed log log' pf.val
      | .Err e => vkErr log.bad pf.val = some e ∧ log' = log ⦄ := by
  unfold ultrahonk_core.vk.load_vk
  step with parse_vk_spec log inf pf as ⟨res, hres⟩
  rcases res with vk | e
  swap
  · ques
    exact ⟨hres, trivial⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with keccak_spec log pf hc hd as ⟨d, log1, hdg, hh⟩
  step with PublicInputs.from_array_v d as ⟨f, hf⟩
  rw [hdg] at hf
  exact ⟨hres.1, hres.2, hf, hh⟩

end Vk
