import FieldProof.TranscriptRefLate
/-! develop's `generate_transcript` (`src/reference_transcript.rs`) over any `Keccak` that answers from `D` (`Sim`): on a
decoded proof `PP`, it derives the model challenges and records the model hashes. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Claims (U4)

/-- A reference value that holds challenge `k` is challenge `k`. -/
theorem chal_of_rv (D : Slice (Array U8 32#usize)) (x : U4) (k : ℕ) (h : RV x (chal D k : F)) :
    u256 x = chal D k := by
  have e := h.2
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt (chal_lt D k)] at e

/-- A value that is challenge `k` when `c` holds, else zero. -/
theorem rv_ite (D : Slice (Array U8 32#usize)) (x : U4) (c : Prop) [Decidable c] (k : ℕ)
    (h : u256 x = if c then chal D k else 0) : RV x (if c then (chal D k : F) else 0) := by
  split_ifs at h ⊢
  · exact rv_chal D x k h
  · exact rv_zero x h

/-- develop's transcript on a decoded proof derives the model challenges and records the
model hashes. -/
theorem transcript_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (hs : R s ⟨[], []⟩) (zk : Bool) (pf : List U8)
    (n : Usize) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 25) (_ : pf.length = 32 * pwords zk n.val)
    (P : reference_transcript.Proof) (hP : PP zk n.val pf P) (vk : U4) (_ : u256 vk < r) :
    reference_transcript.generate_transcript I s P pi vk n ⦃ t s' =>
      RefT D zk n.val t ∧ R s' (model D pi.val pf zk (u256 vk) n.val) ⦄ := by
  have hP' := hP
  obtain ⟨-, -, -, -, -, -, -, hli, hzp, hsu, -, hgf, -, hsq, hz⟩ := hP'
  unfold reference_transcript.generate_transcript
  step with relparams_ref D pi K s hs zk n.val pf P hP vk as ⟨rp, s1, h1, h2, h3, h4, hs1⟩
  step with alpha_ref D pi K s1 _ hs1 (by simp) pf (a0 zk + 6) P hli hzp rp.gamma
    (by simpa using h4) as ⟨al, s2, hal, hs2⟩
  step as ⟨f, hf2⟩
  have hf : u256 f = chal D 4 := by
    rw [hf2, ← getElem!_pos]; apply chal_of_rv; simpa using hal 0 (by omega)
  step with gate_ref D pi K s2 _ hs2 (by simp) f (by simpa using hf) n hn1 hn as ⟨gc, s3, hgc, hs3⟩
  have hg0 : RV (gc.val[0]!) (chal D 5 : F) := by
    simpa [show 0 < n.val by omega] using hgc 0 (by omega)
  have hal' : ∀ i < 30, RV (al.val[i]!) (alphaV D i) := by
    intro i hi; simpa [alphaV] using hal i hi
  have hgc' : ∀ j < 25, RV (gc.val[j]!) (gateV D n.val j) := by
    intro j hj; simpa [gateV] using hgc j hj
  cases hzk : P.zk with
  | none =>
    rw [hzk] at hz
    subst hz
    simp only
    step as ⟨g0', hg2⟩
    have hg : u256 g0' = chal D 5 := by
      rw [hg2, ← getElem!_pos]; exact chal_of_rv D _ 5 hg0
    have hm6 : (M.step D (M.step D (M.step D (M.step D (M.step D ((⟨[], []⟩ : M).hash
        (be32 (u256 vk) ++ pi.val ++ seg pf 0 (a0 false))) []) (seg pf (a0 false) 6)) [])
        (seg pf (a0 false + 6) 4)) []) = preM D pi.val pf false (u256 vk) := by
      simp [preM]
    rw [hm6] at hs3
    have hl6 : (preM D pi.val pf false (u256 vk)).lens.length = 6 := by simp [preM]
    step with sumcheck_ref D pi K s3 _ hs3 pf false P (by rw [hzk]; rfl) n hn
      (by rw [hl6]; omega) hsu g0' (by rw [hl6]; exact hg) as ⟨su, p, s4, hr1, hr2, hr3⟩
    have hl8 := sumM_length D pf (u0 false) (ulen false) (preM D pi.val pf false (u256 vk)) n.val
    rw [hl6] at hl8
    step with rho_ref D pi K s4 _ hr1 (by rw [hl8]; omega) false n.val pf P hP p
      (by rw [hr2, hl8, hl6]) as ⟨rho, s5, hrho, hs5⟩
    step with gemini_ref D pi K s5 _ hs5 (by simp [hl8]; omega) pf (f0 false n.val) P n hn1 hn
      hgf rho (by simpa [hl8] using hrho) as ⟨gem, s6, hgem, hs6⟩
    step with nu_ref D pi K s6 _ hs6 (by simp [hl8]; omega) false n hn pf P hP gem
      (by simpa [hl8] using hgem) as ⟨nu, s7, hnu, hs7⟩
    step with z_ref D pi K s7 _ hs7 (by simp [hl8]; omega) pf (h0 false n.val) P hsq nu
      (by simpa [hl8] using hnu) as ⟨zc, s8, hzc, hs8⟩
    refine ⟨⟨rv_chal D _ 0 h1, rv_chal D _ 1 h2, rv_chal D _ 2 h3, rv_chal D _ 3 h4, hal', hgc',
      rfl, ?_, ?_, ?_, ?_, ?_⟩, hs8⟩
    · intro j hj
      have := hr3 j hj
      rw [hl6] at this
      unfold uV
      convert rv_ite D _ (j < n.val) (6 + j) this using 3
      simp [zb]
    · exact rv_chal D _ _ (by rw [hrho, hl8]; simp [zb])
    · exact rv_chal D _ _ (by rw [hgem]; congr 1; simp [hl8, zb]; omega)
    · exact rv_chal D _ _ (by rw [hnu]; congr 1; simp [hl8, zb]; omega)
    · exact rv_chal D _ _ (by rw [hzc]; congr 1; simp [hl8, zb]; omega)
  | some Z =>
    rw [hzk] at hz
    obtain ⟨rfl, hgmp, hlc0, hls, -, -, -, -, -⟩ := hz
    simp only
    step as ⟨g0', hg2⟩
    have hg : u256 g0' = chal D 5 := by
      rw [hg2, ← getElem!_pos]; exact chal_of_rv D _ 5 hg0
    step as ⟨c, hc2⟩
    have hc : PG pf (a0 true + 10) c := by rw [hc2, ← getElem!_pos]; exact hlc0
    step with libra_ref D pi K s3 _ hs3 (by simp) pf (a0 true + 10) c hc Z.libra_sum hls g0'
      (by simpa using hg) as ⟨x, hlb, hs3'⟩
    obtain ⟨lb, s3'⟩ := x
    dsimp only at hlb hs3' ⊢
    have hm6 : (M.step D (M.step D (M.step D (M.step D (M.step D (M.step D ((⟨[], []⟩ : M).hash
        (be32 (u256 vk) ++ pi.val ++ seg pf 0 (a0 true))) []) (seg pf (a0 true) 6)) [])
        (seg pf (a0 true + 6) 4)) []) (seg pf (a0 true + 10) 3)) =
        preM D pi.val pf true (u256 vk) := by
      simp [preM]
    rw [hm6] at hs3'
    have hl6 : (preM D pi.val pf true (u256 vk)).lens.length = 7 := by simp [preM]
    step with sumcheck_ref D pi K s3' _ hs3' pf true P (by rw [hzk]; rfl) n hn
      (by rw [hl6]; omega) hsu lb (by rw [hl6]; simpa using hlb) as ⟨su, p, s4, hr1, hr2, hr3⟩
    have hl8 := sumM_length D pf (u0 true) (ulen true) (preM D pi.val pf true (u256 vk)) n.val
    rw [hl6] at hl8
    step with rho_ref D pi K s4 _ hr1 (by rw [hl8]; omega) true n.val pf P hP p
      (by rw [hr2, hl8, hl6]) as ⟨rho, s5, hrho, hs5⟩
    step with gemini_ref D pi K s5 _ hs5 (by simp [hl8]; omega) pf (f0 true n.val) P n hn1 hn
      hgf rho (by simpa [hl8] using hrho) as ⟨gem, s6, hgem, hs6⟩
    step with nu_ref D pi K s6 _ hs6 (by simp [hl8]; omega) true n hn pf P hP gem
      (by simpa [hl8] using hgem) as ⟨nu, s7, hnu, hs7⟩
    step with z_ref D pi K s7 _ hs7 (by simp [hl8]; omega) pf (h0 true n.val) P hsq nu
      (by simpa [hl8] using hnu) as ⟨zc, s8, hzc, hs8⟩
    refine ⟨⟨rv_chal D _ 0 h1, rv_chal D _ 1 h2, rv_chal D _ 2 h3, rv_chal D _ 3 h4, hal', hgc',
      ⟨rfl, rv_chal D _ 6 (by simpa using hlb)⟩, ?_, ?_, ?_, ?_, ?_⟩, hs8⟩
    · intro j hj
      have := hr3 j hj
      rw [hl6] at this
      unfold uV
      convert rv_ite D _ (j < n.val) (7 + j) this using 3
      simp [zb]
    · exact rv_chal D _ _ (by rw [hrho, hl8]; simp [zb])
    · exact rv_chal D _ _ (by rw [hgem]; congr 1; simp [hl8, zb]; omega)
    · exact rv_chal D _ _ (by rw [hnu]; congr 1; simp [hl8, zb]; omega)
    · exact rv_chal D _ _ (by rw [hzc]; congr 1; simp [hl8, zb]; omega)

end Tx
