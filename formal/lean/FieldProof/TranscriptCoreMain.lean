import FieldProof.TranscriptCoreSum
/-! Spec of the core's `generate_transcript` over any `Keccak` that answers from `D` (`Sim`): it records `model` and derives
the model challenges `CoreT`. -/
set_option exponentiation.threshold 600
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Rel.Core (FV)

/-- The relation parameters: η and the ROM gamma, then β and γ; the public-input delta is
zero. -/
theorem relparams_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (hs : R s ⟨[], []⟩) (zk : Bool) (pf : List U8)
    (w : Slice U8) (hw : w.val = pf) (hpf : 32 * (a0 zk + 6) ≤ pf.length) (vk : Array U32 9#usize)
    (V : F) (hv : FV vk V) :
    ultrahonk_core.transcript.generate_relation_parameters_challenges I s zk w vk ⦃ rp s' w' =>
      FV rp.eta (chal D 0 : F) ∧ FV rp.rom_logup_gamma (chal D 1 : F) ∧
      FV rp.beta (chal D 2 : F) ∧ FV rp.gamma (chal D 3 : F) ∧ FV rp.public_inputs_delta 0 ∧
      R s' ((((⟨[], []⟩ : M).hash (be32 V.val ++ pi.val ++ seg pf 0 (a0 zk))).step D
        []).step D (seg pf (a0 zk) 6) |>.step D []) ∧ w'.val = pf.drop (32 * (a0 zk + 6)) ⦄ := by
  unfold ultrahonk_core.transcript.generate_relation_parameters_challenges
  step with eta_core D pi K s ⟨[], []⟩ hs (by simp) (by simp) zk pf w hw (by omega) vk V hv as
    ⟨er, s1, w1, he1, he2, hs1, hw1⟩
  obtain ⟨eta, rom⟩ := er
  simp only at he1 he2 hs1 hw1 ⊢
  step with beta_gamma_core D pi K s1 _ hs1 (by simp [M.step, M.hash]) pf (a0 zk) w1 hw1 hpf rom
    (by simpa [M.step, M.hash] using he2) as ⟨bg, s2, w2, hb1, hb2, hs2, hw2⟩
  obtain ⟨beta, gamma⟩ := bg
  simp only at hb1 hb2 hs2 hw2 ⊢
  refine (spec_ok _).mpr ?_
  refine ⟨by simpa using he1, by simpa using he2, by simpa [M.step, M.hash] using hb1,
    by simpa [M.step, M.hash] using hb2, Rel.Core.zero_v, hs2, hw2⟩

theorem transcript_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (hs : R s ⟨[], []⟩) (zk : Bool) (proof : Slice U8)
    (n : Usize) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 25) (hpf : 32 * pwords zk n.val ≤ proof.length)
    (vk : Array U32 9#usize) (V : F) (hv : FV vk V) :
    ultrahonk_core.transcript.generate_transcript I s zk proof vk n ⦃ t s' =>
      CoreT D zk n.val t ∧ R s' (model D pi.val proof.val zk V.val n.val) ⦄ := by
  have hpl : proof.length = proof.val.length := rfl
  unfold ultrahonk_core.transcript.generate_transcript
  cases zk
  · simp only [pwords, h0, g0, f0, e0, u0, a0, ulen, rholen, zb, ite_false, Bool.false_eq_true]
      at hpf
    step with relparams_core D pi K s hs false proof.val proof rfl (by simp [a0, zb]; omega) vk V hv
      as ⟨rp, s1, w1, h1, h2, h3, h4, h5, hs1, hw1⟩
    step with alpha_core D pi K s1 _ hs1 (by simp [M.step, M.hash]) proof.val (a0 false + 6) w1 hw1
      (by simp [a0, zb]; omega) rp.gamma (by simpa [M.step, M.hash] using h4) as
      ⟨al, s2, w2, hal, hs2, hw2⟩
    step as ⟨f, hf2⟩
    have hf : FV f (chal D 4 : F) := by
      rw [hf2, ← getElem!_pos]; simpa [M.step, M.hash] using hal 0 (by omega)
    step with gate_core D pi K s2 _ hs2 (by simp [M.step, M.hash]) f
      (by simpa [M.step, M.hash] using hf) n hn1 as ⟨gc, s3, hgc, hs3⟩
    simp only [Bool.false_eq_true, ite_false, bind_ok]
    step as ⟨g0', hg2⟩
    have hg : FV g0' (chal D 5 : F) := by
      have := hgc 0 (by omega)
      rw [ite_eq_left (by omega)] at this
      rw [hg2, ← getElem!_pos]; simpa [M.step, M.hash] using this
    step with Rel.Core.clone_v g0' _ hg as ⟨b, hb⟩
    have hm6 : (M.step D (M.step D (M.step D (M.step D (M.step D ((⟨[], []⟩ : M).hash
        (be32 V.val ++ pi.val ++ seg proof.val 0 (a0 false))) []) (seg proof.val (a0 false) 6)) [])
        (seg proof.val (a0 false + 6) 4)) []) = preM D pi.val proof.val false V.val := by
      simp [preM]
    rw [hm6] at hs3
    have hl6 : (preM D pi.val proof.val false V.val).lens.length = 6 := by
      simp [preM, M.step, M.hash]
    step with sumcheck_core D pi K s3 _ hs3 proof.val (u0 false) w2
      (by rw [hw2]; simp [u0, a0, zb]) b (by rw [hl6]; exact hb) false n hn (by rw [hl6]; omega)
      (by simp [u0, a0, ulen, zb]; omega) as ⟨r, s4, w4, hinv⟩
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hinv
    obtain ⟨u, p⟩ := r
    simp only at hr1 hr2 hr3 hr4 ⊢
    have hl8 := sumM_length D proof.val (u0 false) (ulen false) (preM D pi.val proof.val false V.val) n.val
    rw [hl6] at hl8
    step with rho_core D pi K s4 _ hr1 (by rw [hl8]; omega) proof.val (e0 false n.val) w4
      (by rw [hr2]; rfl) p (by rw [hl8]; exact hr3) false (by simp [e0, u0, a0, ulen, rholen, zb]; omega)
      as ⟨rho, s5, w5, hst⟩
    obtain ⟨hrho, hs5, hw5⟩ := hst
    step with gemini_core D pi K s5 _ hs5 (by simp [hl8]; omega) proof.val (f0 false n.val) w5
      (by rw [hw5]; rfl) rho (by simpa [hl8] using hrho) n hn
      (by simp [f0, e0, u0, a0, ulen, rholen, zb]; omega) as ⟨gem, s6, w6, hst⟩
    obtain ⟨hgem, hs6, hw6⟩ := hst
    step with nu_core D pi K s6 _ hs6 (by simp [hl8]; omega) proof.val (g0 false n.val) w6
      (by rw [hw6]; rfl) gem (by simpa [hl8] using hgem) false n hn
      (by simp [g0, f0, e0, u0, a0, ulen, rholen, zb]; omega) as ⟨nu, s7, w7, hst⟩
    obtain ⟨hnu, hs7, hw7⟩ := hst
    step with z_core D pi K s7 _ hs7 (by simp [hl8]; omega) proof.val (h0 false n.val) w7
      (by rw [hw7]; rfl) nu (by simpa [hl8] using hnu)
      (by simp [h0, g0, f0, e0, u0, a0, ulen, rholen, zb]; omega) as ⟨zc, s8, w8, hst⟩
    obtain ⟨hzc, hs8, hw8⟩ := hst
    refine ⟨?_, hs8⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simpa [M.step, M.hash, alphaV] using hal i hi
    · intro j hj; simpa [M.step, M.hash, gateV] using hgc j hj
    · intro j hj; simpa [uV, zb, hl6] using hr4 j hj
    · simpa [hl8, zb] using hrho
    · convert hgem using 3; simp [hl8, zb]; omega
    · convert hnu using 3; simp [hl8, zb]; omega
    · convert hzc using 3; simp [hl8, zb]; omega
  · simp only [pwords, h0, g0, f0, e0, u0, a0, ulen, rholen, zb, ite_true]
      at hpf
    step with relparams_core D pi K s hs true proof.val proof rfl (by simp [a0, zb]; omega) vk V hv
      as ⟨rp, s1, w1, h1, h2, h3, h4, h5, hs1, hw1⟩
    step with alpha_core D pi K s1 _ hs1 (by simp [M.step, M.hash]) proof.val (a0 true + 6) w1 hw1
      (by simp [a0, zb]; omega) rp.gamma (by simpa [M.step, M.hash] using h4) as
      ⟨al, s2, w2, hal, hs2, hw2⟩
    step as ⟨f, hf2⟩
    have hf : FV f (chal D 4 : F) := by
      rw [hf2, ← getElem!_pos]; simpa [M.step, M.hash] using hal 0 (by omega)
    step with gate_core D pi K s2 _ hs2 (by simp [M.step, M.hash]) f
      (by simpa [M.step, M.hash] using hf) n hn1 as ⟨gc, s3, hgc, hs3⟩
    simp only [↓reduceIte]
    step as ⟨g0', hg2⟩
    have hg : FV g0' (chal D 5 : F) := by
      have := hgc 0 (by omega)
      rw [ite_eq_left (by omega)] at this
      rw [hg2, ← getElem!_pos]; simpa [M.step, M.hash] using this
    step with libra_core D pi K s3 _ hs3 (by simp [M.step, M.hash]) proof.val (a0 true + 10) w2
      (by rw [hw2]) g0' (by simpa [M.step, M.hash] using hg) (by simp [a0, zb]; omega) as
      ⟨r, hst⟩
    obtain ⟨lb, s3', w2'⟩ := r
    obtain ⟨hlb, hs3', hw2'⟩ := hst

    step with Rel.Core.clone_v lb _ hlb as ⟨b, hb⟩
    have hm6 : (M.step D (M.step D (M.step D (M.step D (M.step D (M.step D ((⟨[], []⟩ : M).hash
        (be32 V.val ++ pi.val ++ seg proof.val 0 (a0 true))) []) (seg proof.val (a0 true) 6)) [])
        (seg proof.val (a0 true + 6) 4)) []) (seg proof.val (a0 true + 10) 3)) =
        preM D pi.val proof.val true V.val := by
      simp [preM]
    rw [hm6] at hs3'
    have hl6 : (preM D pi.val proof.val true V.val).lens.length = 7 := by
      simp [preM, M.step, M.hash]
    step with sumcheck_core D pi K s3' _ hs3' proof.val (u0 true) w2'
      (by rw [hw2']; simp [u0, a0, zb]) b (by rw [hl6]; exact hb) true n hn (by rw [hl6]; omega)
      (by simp [u0, a0, ulen, zb]; omega) as ⟨r, s4, w4, hinv⟩
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hinv
    obtain ⟨u, p⟩ := r
    simp only at hr1 hr2 hr3 hr4 ⊢
    have hl8 := sumM_length D proof.val (u0 true) (ulen true) (preM D pi.val proof.val true V.val) n.val
    rw [hl6] at hl8
    step with rho_core D pi K s4 _ hr1 (by rw [hl8]; omega) proof.val (e0 true n.val) w4
      (by rw [hr2]; rfl) p (by rw [hl8]; exact hr3) true (by simp [e0, u0, a0, ulen, rholen, zb]; omega)
      as ⟨rho, s5, w5, hst⟩
    obtain ⟨hrho, hs5, hw5⟩ := hst
    step with gemini_core D pi K s5 _ hs5 (by simp [hl8]; omega) proof.val (f0 true n.val) w5
      (by rw [hw5]; rfl) rho (by simpa [hl8] using hrho) n hn
      (by simp [f0, e0, u0, a0, ulen, rholen, zb]; omega) as ⟨gem, s6, w6, hst⟩
    obtain ⟨hgem, hs6, hw6⟩ := hst
    step with nu_core D pi K s6 _ hs6 (by simp [hl8]; omega) proof.val (g0 true n.val) w6
      (by rw [hw6]; rfl) gem (by simpa [hl8] using hgem) true n hn
      (by simp [g0, f0, e0, u0, a0, ulen, rholen, zb]; omega) as ⟨nu, s7, w7, hst⟩
    obtain ⟨hnu, hs7, hw7⟩ := hst
    step with z_core D pi K s7 _ hs7 (by simp [hl8]; omega) proof.val (h0 true n.val) w7
      (by rw [hw7]; rfl) nu (by simpa [hl8] using hnu)
      (by simp [h0, g0, f0, e0, u0, a0, ulen, rholen, zb]; omega) as ⟨zc, s8, w8, hst⟩
    obtain ⟨hzc, hs8, hw8⟩ := hst
    refine ⟨?_, hs8⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ⟨rfl, by simpa [M.step, M.hash] using hlb⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; simpa [M.step, M.hash, alphaV] using hal i hi
    · intro j hj; simpa [M.step, M.hash, gateV] using hgc j hj
    · intro j hj; have := hr4 j hj; rw [hl6] at this; convert this using 3; simp [uV, zb]
    · simpa [hl8, zb] using hrho
    · convert hgem using 3; simp [hl8, zb]; omega
    · convert hnu using 3; simp [hl8, zb]; omega
    · convert hzc using 3; simp [hl8, zb]; omega


end Tx
