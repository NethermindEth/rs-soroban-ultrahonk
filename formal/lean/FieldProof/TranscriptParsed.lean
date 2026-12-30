import FieldProof.VkHost
import FieldProof.TranscriptBytes
import FieldProof.TranscriptHostLog
import FieldProof.TranscriptRefDefs
import FieldProof.TranscriptCore
/-! A proof that develop's parser accepts holds the words that the transcript reads (`Tx.PP`):
each scalar the parser returns encodes back to its word, because the parser checked that the
word is below `r`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F)
open Claims (U4)
open Parser (numAt Canon firstErr loadErr LW LS LO opt It W RefOut LenOk L8 lim cnt oS oO)

/-- A word encodes from its number. -/
theorem be32_numAt (pf : List U8) (o : ℕ) (hl : 32 * (o + 1) ≤ pf.length) :
    be32 (numAt pf o) = seg pf o 1 := by
  have hs : (seg pf o 1).length = 32 := by rw [seg_length _ _ _ (by omega)]
  have hw : (Array.from (n := 32#usize) (seg pf o 1) (by simpa using hs)).val = seg pf o 1 := by
    simp [Array.from_val]
  rw [← Parser.beNum_of_seg pf o _ hw hl, be32_beNum, hw]

/-- A canonical value of a number below `r` is that number. -/
theorem u256_of_rv (x : U4) (m : ℕ) (h : RV x (m : F)) (hm : m < r) : u256 x = m := by
  have e := h.2
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt hm] at e

/-- A scalar read from a word below `r` encodes to the word. -/
theorem pw_of_rv (pf : List U8) (o : ℕ) (x : U4) (h : RV x (numAt pf o : F)) (hc : numAt pf o < r)
    (hl : 32 * (o + 1) ≤ pf.length) : PW pf o x := by
  unfold PW
  rw [u256_of_rv x _ h hc, be32_numAt pf o hl]

/-- A number whose first `m` bytes are zero is below `256 ^ j`, for `j` more bytes. -/
theorem beAcc_top (b : ℕ → ℕ) (hb : ∀ k, b k < 256) (m : ℕ) (h0 : ∀ k < m, b k = 0) (j : ℕ) :
    PublicInputs.beAcc b (m + j) < 256 ^ j := by
  induction j with
  | zero =>
    have : ∀ n ≤ m, PublicInputs.beAcc b n = 0 := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih => simp only [PublicInputs.beAcc]; rw [ih (by omega), h0 n (by omega)]
    simp [this m le_rfl]
  | succ j ih =>
    rw [← Nat.add_assoc]
    simp only [PublicInputs.beAcc, pow_succ]
    have := hb (m + j)
    omega

/-- A pairing-point limb that fits its width is below `r`. -/
theorem fit_lt (L : L8) (h : Parser.Fit L) (k : ℕ) (hk : k < 8) :
    Consistency.Core.beNum (lim L k) < r := by
  rw [← PublicInputs.beAcc_32]
  have h0 : ∀ j < 15, PublicInputs.bytes (lim L k) j = 0 := by
    intro j hj
    unfold PublicInputs.bytes
    rw [h k hk j (by unfold Parser.wd; split <;> omega)]
    rfl
  have := beAcc_top (PublicInputs.bytes (lim L k)) (fun k => by unfold PublicInputs.bytes; scalar_tac)
    15 h0 17
  refine lt_trans this ?_
  unfold r; norm_num

/-- When a list of elements passes its checks, so do both of its parts. -/
theorem fe_app {bad : Slice (Array U8 64#usize)} {pf : List U8} {l1 l2 : List It} {o : ℕ}
    (h : firstErr bad pf (l1 ++ l2) o = none) :
    firstErr bad pf l1 o = none ∧ firstErr bad pf l2 (o + W l1) = none := by
  cases h1 : firstErr bad pf l1 o with
  | none => exact ⟨rfl, by rw [← Parser.fe_none l2 h1 rfl]; exact h⟩
  | some e => rw [Parser.fe_some l2 h1] at h; simp at h

/-- Scalars that pass their checks are below `r`. -/
theorem fe_canon {bad : Slice (Array U8 64#usize)} {pf : List U8} {n o : ℕ}
    (h : firstErr bad pf (List.replicate n .s) o = none) : Canon pf o n := by
  by_contra hc
  rw [Parser.fe_rep_s] at h
  simp [hc] at h

theorem fe_one {bad : Slice (Array U8 64#usize)} {pf : List U8} {o : ℕ}
    (h : firstErr bad pf [.s] o = none) : numAt pf o < r := by
  by_contra hc
  rw [Parser.fe_s] at h
  simp [hc] at h

/-- The scalars of an accepted proof are below `r`. -/
theorem canon_of_load {bad : Slice (Array U8 64#usize)} {zk : Bool} {n : ℕ} {pf : List U8} {L : L8}
    (h : loadErr bad zk n pf L = none) :
    LenOk zk n pf.length ∧ Parser.Fit L ∧ (zk = true → numAt pf 28 < r) ∧
      Canon pf (oS zk) (n * cnt zk) ∧ (zk = true → numAt pf (oS zk + n * cnt zk) < r) ∧
      Canon pf (oS zk + n * cnt zk + zb zk) 41 ∧
      (zk = true → numAt pf (oS zk + n * cnt zk + 42) < r) ∧
      Canon pf (oO zk n + 2 * (n - 1)) n ∧
      Canon pf (oO zk n + 2 * (n - 1) + n) (4 * zb zk) := by
  unfold loadErr at h
  split at h
  swap
  · simp at h
  rename_i hL
  split at h
  · simp at h
  rename_i hp
  have hF : Parser.Fit L := by
    by_contra hF
    simp [Parser.ppErr, hF] at hp
  refine ⟨hL, hF, ?_⟩
  obtain ⟨h1, h2⟩ := fe_app h
  obtain ⟨h2, h3⟩ := fe_app h2
  rw [Parser.W_LW] at h2 h3
  rw [Parser.W_LS] at h3
  unfold LS at h2
  unfold LO at h3
  obtain ⟨a1, a2⟩ := fe_app h2
  obtain ⟨-, b2⟩ := fe_app h3
  obtain ⟨b2, b3⟩ := fe_app b2
  obtain ⟨b3, -⟩ := fe_app b3
  simp only [Parser.W_rep, It.w, Nat.mul_one] at a2 b2 b3
  have a1 := fe_canon a1
  have b2 := fe_canon b2
  have b3 := fe_canon b3
  obtain ⟨a2, a3⟩ := fe_app a2
  obtain ⟨a3, a4⟩ := fe_app a3
  have a3 := fe_canon a3
  obtain ⟨a4, -⟩ := fe_app a4
  have e1 : 8 + (16 + 5 * Parser.z zk) = oS zk := by unfold oS; omega
  rw [e1] at a1 a2 a3 a4 b2 b3
  have e2 : oS zk + (n * cnt zk + 41 + 6 * Parser.z zk) + (n - 1) * 2 = oO zk n + 2 * (n - 1) := by
    unfold oO; omega
  rw [e2] at b2 b3
  cases zk
  · simp only [Bool.false_eq_true, false_implies, true_and]
    exact ⟨a1, by simpa [opt, W, zb] using a3, b2, by simpa using b3⟩
  · simp only [opt, ite_true, W, It.w, Parser.W_rep] at a2 a3 a4
    refine ⟨fun _ => ?_, a1, fun _ => fe_one a2, by simpa [zb] using a3, fun _ => ?_, b2, b3⟩
    · unfold LW at h1
      obtain ⟨-, h1⟩ := fe_app h1
      obtain ⟨-, h1⟩ := fe_app h1
      simp only [opt, ite_true] at h1
      obtain ⟨-, h1⟩ := fe_app h1
      simpa [Parser.W_rep, W, It.w] using fe_one h1
    · simpa [Nat.add_assoc] using fe_one a4

/-- An accepted proof has the length the transcript expects. -/
theorem tot_pwords (zk : Bool) (n : ℕ) : Parser.Tot zk n = pwords zk n := by
  cases zk <;>
    simp [Parser.Tot, pwords, h0, g0, f0, e0, u0, a0, ulen, rholen, zb, cnt] <;> omega

/-- develop's parsed proof holds the words the transcript reads. -/
theorem pp_of_refOut {bad : Slice (Array U8 64#usize)} {zk : Bool} {n : ℕ} {pf : List U8} {L : L8}
    {P : reference_transcript.Proof} (h : loadErr bad zk n pf L = none)
    (hL : ∀ k < 8, (lim L k).val = seg pf k 1) (hP : RefOut zk n pf L P) :
    1 ≤ n ∧ n ≤ 25 ∧ pf.length = 32 * pwords zk n ∧ PP zk n pf P := by
  obtain ⟨⟨hn1, hn, hlen⟩, hF, c1, c2, c3, c4, c5, c6, c7⟩ := canon_of_load h
  rw [tot_pwords] at hlen
  refine ⟨hn1, hn, hlen, ?_⟩
  obtain ⟨ex, hz, hpp, ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩, hr, hev, hzs, hg, ha, hpe, hq, -⟩ := hP
  have eS : oS zk = u0 zk := by cases zk <;> rfl
  have eU : cnt zk = ulen zk := rfl
  have eE : oS zk + n * cnt zk = e0 zk n := by unfold e0; rw [eS, eU, Nat.mul_comm]
  have eO : oO zk n = f0 zk n := by unfold oO f0 rholen; rw [eE]; simp only [Parser.z]; omega
  have hW : pwords zk n = u0 zk + ulen zk * n + rholen zk + 2 * (n - 1) + n + 4 * zb zk + 4 := by
    simp only [pwords, h0, g0, f0, e0]
  have hrl : rholen zk = 41 + 6 * zb zk := rfl
  have hE : e0 zk n = u0 zk + ulen zk * n := rfl
  have hf0 : f0 zk n = e0 zk n + rholen zk := rfl
  have hg0 : g0 zk n = f0 zk n + 2 * (n - 1) := rfl
  have hu0 : u0 zk = 24 + 5 * zb zk := by cases zk <;> rfl
  rw [eE] at c3 c4 c5 hzs
  simp only [eE] at hev
  rw [eO] at c6 c7 hpe hq
  refine ⟨fun k hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi j hj => ?_, fun e he => ?_,
    fun f hf => ?_, fun a hak => ?_, ?_, ?_⟩
  · unfold PW
    rw [u256_of_rv _ _ (hpp k hk) (fit_lt L hF k hk), be32_beNum, hL k hk]
  · exact w1
  · unfold PG; rw [w2]; congr 1; simp only [Parser.z]; omega
  · unfold PG; rw [w3]; congr 1; simp only [Parser.z]; omega
  · unfold PG; rw [w4]; congr 1; simp only [Parser.z, a0]; omega
  · unfold PG; rw [w5]; congr 1; simp only [Parser.z, a0]; omega
  · unfold PG; rw [w6]; congr 1; simp only [Parser.z, a0]; omega
  · unfold PG; rw [w7]; congr 1; simp only [Parser.z, a0]; omega
  · unfold PG; rw [w8]; congr 1; simp only [Parser.z, a0]; omega
  · have hu : ulen zk ≤ 9 := by cases zk <;> simp [ulen, zb]
    have h1 := hr i (by omega) j (by omega)
    have hlt : i * ulen zk + j < n * ulen zk := by
      calc i * ulen zk + j < i * ulen zk + ulen zk := by omega
        _ = (i + 1) * ulen zk := by ring
        _ ≤ n * ulen zk := Nat.mul_le_mul_right _ (by omega)
    have hc := c2 (i * ulen zk + j) (by rw [eU]; exact hlt)
    have e : oS zk + i * cnt zk + j = u0 zk + ulen zk * i + j := by rw [eS, eU, Nat.mul_comm]
    have hmc : n * ulen zk = ulen zk * n := Nat.mul_comm _ _
    have hmi : i * ulen zk = ulen zk * i := Nat.mul_comm _ _
    simp only [Parser.mR, hi, eU, hj, and_self, ite_true] at h1
    rw [eU] at e
    rw [e] at h1
    rw [show oS zk + (i * ulen zk + j) = u0 zk + ulen zk * i + j by omega] at hc
    exact pw_of_rv pf _ _ h1 hc (by omega)
  · exact pw_of_rv pf _ _ (hev e he) (c4 e he) (by omega)
  · unfold PG
    have := hg f (by omega)
    simp only [Parser.mF, hf, ite_true, eO] at this
    exact this
  · have h1 := ha a (by omega)
    simp only [Parser.mA, hak, ite_true, eO] at h1
    exact pw_of_rv pf _ _ h1 (c6 a hak) (by omega)
  · unfold PG; rw [hq]; rfl
  · cases zk
    · rw [hz]; simp
    · rw [hz]
      simp only [ite_true, true_and]
      obtain ⟨z1, z2, z3⟩ := w9 rfl
      obtain ⟨y1, y2, y3, y4⟩ := hzs rfl
      have hz1 : zb true = 1 := rfl
      have ha0 : a0 true = 16 := rfl
      refine ⟨z1, z2, ?_, ?_, ?_, y3, y4, fun l hl => ?_⟩
      · exact pw_of_rv pf _ _ z3 (c1 rfl) (by omega)
      · exact pw_of_rv pf _ _ y1 (c3 rfl) (by omega)
      · exact pw_of_rv pf _ _ y2 (c5 rfl) (by omega)
      · exact pw_of_rv pf _ _ (hpe rfl l hl) (c7 l (by omega)) (by omega)

/-- What the transcript needs of a proof that develop's `load_proof` accepts, on a `HostLog`. -/
theorem pp_of_load (log : host_log.HostLog) (zk : Bool) (n : Usize) (pf : Slice U8)
    (P : reference_transcript.Proof)
    (h : reference_proof.load_proof Vk.LR log zk n pf = ok (.Ok P)) :
    1 ≤ n.val ∧ n.val ≤ 25 ∧ pf.length = 32 * pwords zk n.val ∧ PP zk n.val pf.val P := by
  have hs := Parser.ref_load_proof_spec log zk n pf
  have h' : reference_proof.load_proof Parser.HR log zk n pf = ok (.Ok P) := h
  rw [h'] at hs
  obtain ⟨L, hL, hn, hP⟩ := (spec_ok _).mp hs
  exact pp_of_refOut hn (hL (canon_of_load hn).1) hP

end Tx
