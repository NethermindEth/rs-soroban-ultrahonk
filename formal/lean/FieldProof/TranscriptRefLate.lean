import FieldProof.TranscriptRef
/-! Specs of the later stages of develop's `generate_transcript`: the libra challenge, the
sumcheck rounds, ρ, the Gemini r, the Shplonk ν and z. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Claims (U4)

/-- The libra challenge: the first libra commitment and the libra sum. -/
theorem libra_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (pf : List U8) (o : ℕ) (c : Array U8 64#usize) (hc : PG pf o c) (sum : U4)
    (hsum : PW pf (o + 2) sum) (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_libra_challenge I s prev c sum ⦃ u s' =>
      u256 u = chal D m.lens.length ∧ R s' (m.step D (seg pf o 3)) ⦄ := by
  unfold reference_transcript.generate_libra_challenge
  step with after_spec prev as ⟨r0, hr0⟩
  step with rpoint_spec r0 _ hr0 (by simp) _ as ⟨r1, hr1⟩
  step with rfr_spec r1 _ hr1 (by simp) sum as ⟨r2, hr2⟩
  rw [hc, hsum, List.append_assoc, seg_app pf o 2 (o + 2) 1 rfl] at hr2
  exact stage_finish D pi K s m hs hk prev hp r2 _ hr2

/-- The words of one sumcheck round. -/
theorem sum_inner (pf : List U8) (o L : ℕ) (hL : L ≤ 9)
    (a : Array (Array U4 9#usize) 25#usize) (i : Usize) (hi : i.val < 25)
    (ha : ∀ j < L, PW pf (o + j) ((a.val[i.val]!).val[j]!)) (len : Usize) (hlen : len.val = L)
    (r : reference_transcript.Round) (c : List U8) (hr : RR r c) (hc : c.length ≤ 32) :
    reference_transcript.generate_sumcheck_challenges_loop0_loop0 a len i r 0#usize ⦃ r' =>
      RR r' (c ++ seg pf o L) ⦄ := by
  unfold reference_transcript.generate_sumcheck_challenges_loop0_loop0
  apply loop.spec_decr_nat (measure := fun st => L - st.2.val)
    (inv := fun st => st.2.val ≤ L ∧ RR st.1 (c ++ seg pf o st.2.val))
  · rintro ⟨q, j⟩ ⟨hj, hq⟩
    unfold reference_transcript.generate_sumcheck_challenges_loop0_loop0.body
    dsimp only at hj hq ⊢
    split
    · have hjL : j.val < L := by scalar_tac
      step as ⟨a1, ha1'⟩
      step as ⟨u, hu'⟩
      have := seg_le pf o j.val
      step with rfr_spec q _ hq (by simp; omega) u as ⟨q1, hq1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      have e := ha j.val hjL
      rw [hu', ← getElem!_pos, ha1', ← getElem!_pos] at hq1
      rw [e, List.append_assoc, seg_app pf o j.val (o + j.val) 1 rfl] at hq1
      rw [hj1]; exact hq1
    · have : j.val = L := by scalar_tac
      simp only [spec_ok]
      rw [← this]; exact hq
  · exact ⟨by simp, by simpa using hr⟩

/-- The sumcheck rounds as a loop: after `i` rounds the record is `sumM … i`. -/
theorem sum_outer (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (pf : List U8) (m : M)
    (o L : ℕ) (hL : L ≤ 9) (a : Array (Array U4 9#usize) 25#usize) (n : Usize)
    (hn : n.val ≤ 25) (hk : m.lens.length + n.val < 64)
    (ha : ∀ i < n.val, ∀ j < L, PW pf (o + L * i + j) ((a.val[i]!).val[j]!)) (len : Usize)
    (hlen : len.val = L) (s : κ) (hs : R s m) (prev : U4)
    (hp : u256 prev = chal D (m.lens.length - 1)) (ch : Array U4 25#usize)
    (hch : ∀ j < 25, u256 (ch.val[j]!) = 0) :
    reference_transcript.generate_sumcheck_challenges_loop0 I s a n len prev ch 0#usize ⦃ res =>
      R res.1 (sumM D pf o L m n.val) ∧
      u256 res.2.1 = chal D (m.lens.length + n.val - 1) ∧
      ∀ j < 25, u256 (res.2.2.val[j]!) =
        if j < n.val then chal D (m.lens.length + j) else 0 ⦄ := by
  unfold reference_transcript.generate_sumcheck_challenges_loop0
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.2.2.val)
    (inv := fun st => st.2.2.2.val ≤ n.val ∧ R st.1 (sumM D pf o L m st.2.2.2.val) ∧
      u256 st.2.1 = chal D (m.lens.length + st.2.2.2.val - 1) ∧
      ∀ j < 25, u256 (st.2.2.1.val[j]!) =
        if j < st.2.2.2.val then chal D (m.lens.length + j) else 0)
  · rintro ⟨k, p, c, i⟩ ⟨hi, hk', hp', hc'⟩
    unfold reference_transcript.generate_sumcheck_challenges_loop0.body
    simp only [reference_transcript.CONST_PROOF_SIZE_LOG_N]
    dsimp only at hi hk' hp' hc' ⊢
    split
    · split
      · have hin : i.val < n.val := by scalar_tac
        step with after_spec p as ⟨r0, hr0⟩
        step with sum_inner pf (o + L * i.val) L hL a i (by omega)
          (fun j hj => ha i.val hin j hj) len hlen r0 _ hr0 (by simp) as ⟨r1, hr1⟩
        have hlm := sumM_length D pf o L m i.val
        step with stage_finish D pi K k _ hk' (by omega) p (by rw [hp', hlm]) r1 _ hr1 as
          ⟨u, k1, hu, hk1⟩
        step as ⟨c1, hc1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, ?_, ?_, by omega⟩
        · rw [hi1]; simpa [sumM] using hk1
        · rw [hu, hlm, hi1]; congr 1
        · intro j hj
          rw [hc1, hi1]
          by_cases hji : j = i.val
          · subst hji
            rw [get_set_eq _ _ _ (by scalar_tac), ite_eq_left (by omega), hu, hlm]
          · rw [get_set_ne _ _ _ _ hji, hc' j hj]
            by_cases hjl : j < i.val
            · rw [ite_eq_left hjl, ite_eq_left (by omega)]
            · rw [ite_eq_right hjl, ite_eq_right (by omega)]
      · have : i.val = n.val := by scalar_tac
        simp only [spec_ok]
        rw [← this]; exact ⟨hk', hp', hc'⟩
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [← this]; exact ⟨hk', hp', hc'⟩
  · refine ⟨by simp, by simpa [sumM] using hs, by simpa using hp, fun j hj => ?_⟩
    rw [hch j hj]; simp

/-- The sumcheck rounds: `n` rounds of `ulen zk` words from word `u0 zk`. -/
theorem sumcheck_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (pf : List U8) (zk : Bool)
    (P : reference_transcript.Proof) (hzk : P.zk.isSome = zk) (n : Usize) (hn : n.val ≤ 25)
    (hk : m.lens.length + n.val < 64)
    (ha : ∀ i < n.val, ∀ j < ulen zk,
      PW pf (u0 zk + ulen zk * i + j) ((P.sumcheck_univariates.val[i]!).val[j]!))
    (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_sumcheck_challenges I s P prev n ⦃ res s' =>
      R s' (sumM D pf (u0 zk) (ulen zk) m n.val) ∧
      u256 res.2 = chal D (m.lens.length + n.val - 1) ∧
      ∀ j < 25, u256 (res.1.val[j]!) = if j < n.val then chal D (m.lens.length + j) else 0 ⦄ := by
  unfold reference_transcript.generate_sumcheck_challenges
  have hlen : reference_transcript.batched_relation_partial_length
      P.zk.isSome ⦃ l => l.val = ulen zk ⦄ := by
    unfold reference_transcript.batched_relation_partial_length
    simp only [hzk]
    cases zk <;> simp [ulen, zb, reference_transcript.ZK_BATCHED_RELATION_PARTIAL_LENGTH,
      reference_transcript.BATCHED_RELATION_PARTIAL_LENGTH]
  dsimp only
  step with hlen as ⟨len, hl⟩
  step with Claims.zero_spec as ⟨z, hz⟩
  have hul : ulen zk ≤ 9 := by unfold ulen zb; split <;> omega
  step with sum_outer D pi K pf m (u0 zk) (ulen zk) hul P.sumcheck_univariates n hn hk ha len
    hl s hs prev hp _
    (fun j hj => by rw [repeat_get _ _ _ hj, hz]) as ⟨s1, p, c, h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

/-- The sumcheck evaluations. -/
theorem rho_loop (pf : List U8) (o : ℕ) (a : Array U4 41#usize)
    (ha : ∀ e < 41, PW pf (o + e) (a.val[e]!)) (r : reference_transcript.Round) (c : List U8)
    (hr : RR r c) (hc : c.length ≤ 64) :
    reference_transcript.generate_rho_challenge_loop a r 0#usize ⦃ r' =>
      RR r' (c ++ seg pf o 41) ⦄ := by
  unfold reference_transcript.generate_rho_challenge_loop
  apply loop.spec_decr_nat (measure := fun st => 41 - st.2.val)
    (inv := fun st => st.2.val ≤ 41 ∧ RR st.1 (c ++ seg pf o st.2.val))
  · rintro ⟨q, i⟩ ⟨hi, hq⟩
    unfold reference_transcript.generate_rho_challenge_loop.body
    simp only [reference_transcript.NUMBER_OF_ENTITIES]
    dsimp only at hi hq ⊢
    split
    · have hi41 : i.val < 41 := by scalar_tac
      step as ⟨u, hu⟩
      have := seg_le pf o i.val
      step with rfr_spec q _ hq (by simp; omega) u as ⟨q1, hq1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hu, ← getElem!_pos, ha i.val hi41, List.append_assoc,
        seg_app pf o i.val (o + i.val) 1 rfl] at hq1
      rw [hi1]; exact hq1
    · have : i.val = 41 := by scalar_tac
      simp only [spec_ok]
      rw [← this]; exact hq
  · exact ⟨by simp, by simpa using hr⟩

/-- ρ: the round of the sumcheck evaluations, with the ZK elements around them. -/
theorem rho_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (zk : Bool) (n : ℕ) (pf : List U8) (P : reference_transcript.Proof) (hP : PP zk n pf P)
    (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_rho_challenge I s P prev ⦃ u s' =>
      u256 u = chal D m.lens.length ∧ R s' (m.step D (seg pf (e0 zk n) (rholen zk))) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hse, -, -, -, hz⟩ := hP
  unfold reference_transcript.generate_rho_challenge
  step with after_spec prev as ⟨r0, hr0⟩
  cases hZ : P.zk with
  | none =>
    rw [hZ] at hz; subst hz
    step with rho_loop pf (e0 false n) P.sumcheck_evaluations
      (fun e he => by simpa [zb] using hse e he) r0 _ hr0 (by simp) as ⟨r2, hr2⟩
    exact stage_finish D pi K s m hs hk prev hp r2 _ (by simpa [rholen, zb] using hr2)
  | some Z =>
    rw [hZ] at hz
    obtain ⟨hzt, -, -, -, hme, hle, hl1, hl2, -⟩ := hz
    subst hzt
    step with rfr_spec r0 _ hr0 (by simp) Z.gemini_masking_eval as ⟨r1, hr1⟩
    rw [hme] at hr1
    step with rho_loop pf (e0 true n + 1) P.sumcheck_evaluations
      (fun e he => by simpa [zb] using hse e he) r1 _ hr1 (by have := seg_le pf (e0 true n) 1; simp; omega) as ⟨r2, hr2⟩
    rw [List.append_assoc, seg_app pf _ 1 _ 41 rfl] at hr2
    have := seg_le pf (e0 true n) 42
    step with rfr_spec r2 _ hr2 (by simp; omega) Z.libra_evaluation as ⟨r3, hr3⟩
    rw [hle, List.append_assoc, seg_app pf _ (1 + 41) _ 1 rfl] at hr3
    step as ⟨c1, hc1'⟩
    have := seg_le pf (e0 true n) 43
    step with rpoint_spec r3 _ hr3 (by simp; omega) c1 as ⟨r4, hr4⟩
    rw [hc1', ← getElem!_pos, hl1, List.append_assoc, seg_app pf _ (1 + 41 + 1) _ 2 rfl] at hr4
    step as ⟨c2, hc2'⟩
    have := seg_le pf (e0 true n) 45
    step with rpoint_spec r4 _ hr4 (by simp; omega) c2 as ⟨r5, hr5⟩
    rw [hc2', ← getElem!_pos, hl2, List.append_assoc,
      seg_app pf _ (1 + 41 + 1 + 2) _ 2 rfl] at hr5
    exact stage_finish D pi K s m hs hk prev hp r5 _ (by simpa [rholen, zb] using hr5)

theorem fc_eq : reference_transcript.FOLD_COMMS = ok 24#usize := by
  apply Library.spec_eq
  unfold reference_transcript.FOLD_COMMS reference_transcript.CONST_PROOF_SIZE_LOG_N
  step*

/-- The Gemini r: the `n - 1` fold commitments. -/
theorem gemini_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (pf : List U8) (o : ℕ) (P : reference_transcript.Proof) (n : Usize) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 25) (hf : ∀ f < n.val - 1, PG pf (o + 2 * f) (P.gemini_fold_comms.val[f]!))
    (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_gemini_r_challenge I s P prev n ⦃ u s' =>
      u256 u = chal D m.lens.length ∧ R s' (m.step D (seg pf o (2 * (n.val - 1)))) ⦄ := by
  unfold reference_transcript.generate_gemini_r_challenge
  step with after_spec prev as ⟨r0, hr0⟩
  have hcnt := sat_sub_val n 1#usize
  rw [show (1#usize : Usize).val = 1 from rfl] at hcnt
  simp only [lift, bind_ok]
  generalize core.num.Usize.saturating_sub n 1#usize = cnt at hcnt ⊢
  apply spec_bind (Pₘ := fun r1 => RR r1 (be32 (u256 prev) ++ seg pf o (2 * (n.val - 1))))
  · unfold reference_transcript.generate_gemini_r_challenge_loop
    apply loop.spec_decr_nat (measure := fun st => cnt.val - st.2.val)
      (inv := fun st => st.2.val ≤ cnt.val ∧
        RR st.1 (be32 (u256 prev) ++ seg pf o (2 * st.2.val)))
    · rintro ⟨q, i⟩ ⟨hi, hq⟩
      unfold reference_transcript.generate_gemini_r_challenge_loop.body
      simp only [fc_eq, bind_ok]
      dsimp only at hi hq ⊢
      split
      · split
        · have hic : i.val < cnt.val := by scalar_tac
          have hi24 : i.val < 24 := by scalar_tac
          step as ⟨c, hc⟩
          have := seg_le pf o (2 * i.val)
          step with rpoint_spec q _ hq (by simp; omega) c as ⟨q1, hq1⟩
          step as ⟨i1, hi1⟩
          refine ⟨by omega, ?_, by omega⟩
          rw [hc, ← getElem!_pos, hf i.val (by omega), List.append_assoc,
            seg_app pf o (2 * i.val) _ 2 rfl] at hq1
          rw [hi1]; convert hq1 using 3
        · have : i.val = cnt.val := by scalar_tac
          simp only [spec_ok]
          rw [← hcnt, ← this]; exact hq
      · have : i.val = cnt.val := by scalar_tac
        simp only [spec_ok]
        rw [← hcnt, ← this]; exact hq
    · exact ⟨by simp, by simpa using hr0⟩
  · intro r1 hr1
    exact stage_finish D pi K s m hs hk prev hp r1 _ hr1

/-- The Gemini evaluations: `n` words from word `o`. -/
theorem nu_loop0 (pf : List U8) (o : ℕ) (P : reference_transcript.Proof) (n : Usize)
    (hn : n.val ≤ 25) (hae : ∀ a < n.val, PW pf (o + a) (P.gemini_a_evaluations.val[a]!))
    (r : reference_transcript.Round) (c : List U8) (hr : RR r c) (hc : c.length ≤ 32) :
    reference_transcript.generate_shplonk_nu_challenge_loop0 P n r 0#usize ⦃ P' r' =>
      P' = P ∧ RR r' (c ++ seg pf o n.val) ⦄ := by
  unfold reference_transcript.generate_shplonk_nu_challenge_loop0
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.val)
    (inv := fun st => st.2.val ≤ n.val ∧ RR st.1 (c ++ seg pf o st.2.val))
  · rintro ⟨q, i⟩ ⟨hi, hq⟩
    unfold reference_transcript.generate_shplonk_nu_challenge_loop0.body
    simp only [reference_transcript.CONST_PROOF_SIZE_LOG_N]
    dsimp only at hi hq ⊢
    split
    · split
      · have hin : i.val < n.val := by scalar_tac
        step as ⟨u, hu⟩
        have := seg_le pf o i.val
        step with rfr_spec q _ hq (by simp; omega) u as ⟨q1, hq1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hu, ← getElem!_pos, hae i.val hin, List.append_assoc,
          seg_app pf _ i.val _ 1 rfl] at hq1
        rw [hi1]; exact hq1
      · have : i.val = n.val := by scalar_tac
        simp only [spec_ok]
        refine ⟨by simp, ?_⟩
        rw [← this]; exact hq
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      refine ⟨by simp, ?_⟩
      rw [← this]; exact hq
  · exact ⟨by simp, by simpa using hr⟩

/-- The libra evaluations of a ZK proof: 4 words from word `o`. -/
theorem nu_loop1 (pf : List U8) (o : ℕ) (Z : reference_transcript.ZkProof)
    (hlp : ∀ l < 4, PW pf (o + l) (Z.libra_poly_evals.val[l]!))
    (r : reference_transcript.Round) (c : List U8) (hr : RR r c) (hc : c.length ≤ 32 + 32 * 25) :
    reference_transcript.generate_shplonk_nu_challenge_loop1 r Z 0#usize ⦃ r' =>
      RR r' (c ++ seg pf o 4) ⦄ := by
  unfold reference_transcript.generate_shplonk_nu_challenge_loop1
  apply loop.spec_decr_nat (measure := fun st => 4 - st.2.val)
    (inv := fun st => st.2.val ≤ 4 ∧ RR st.1 (c ++ seg pf o st.2.val))
  · rintro ⟨q, j⟩ ⟨hj, hq⟩
    unfold reference_transcript.generate_shplonk_nu_challenge_loop1.body
    simp only [reference_transcript.LIBRA_EVALUATIONS]
    dsimp only at hj hq ⊢
    split
    · have hj4 : j.val < 4 := by scalar_tac
      step as ⟨u, hu⟩
      have := seg_le pf o j.val
      step with rfr_spec q _ hq (by simp; omega) u as ⟨q1, hq1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hu, ← getElem!_pos, hlp j.val hj4, List.append_assoc,
        seg_app pf _ j.val _ 1 rfl] at hq1
      rw [hj1]; exact hq1
    · have : j.val = 4 := by scalar_tac
      simp only [spec_ok]
      rw [← this]; exact hq
  · exact ⟨by simp, by simpa using hr⟩

/-- The Shplonk ν: the Gemini evaluations, then the libra evaluations of a ZK proof. -/
theorem nu_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (zk : Bool) (n : Usize) (hn : n.val ≤ 25) (pf : List U8) (P : reference_transcript.Proof)
    (hP : PP zk n.val pf P) (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_shplonk_nu_challenge I s P prev n ⦃ u s' =>
      u256 u = chal D m.lens.length ∧
      R s' (m.step D (seg pf (g0 zk n.val) (n.val + 4 * zb zk))) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hae, -, hz⟩ := hP
  unfold reference_transcript.generate_shplonk_nu_challenge
  step with after_spec prev as ⟨r0, hr0⟩
  step with nu_loop0 pf (g0 zk n.val) P n hn hae r0 _ hr0 (by simp) as ⟨P1, r1, hP1, hr1⟩
  subst hP1
  cases hZ : P1.zk with
  | none =>
    rw [hZ] at hz; subst hz
    exact stage_finish D pi K s m hs hk prev hp r1 (seg pf (g0 false n.val) (n.val + 4 * zb false))
      (by simpa [zb] using hr1)
  | some Z =>
    rw [hZ] at hz
    obtain ⟨hzt, -, -, -, -, -, -, -, hlp⟩ := hz
    subst hzt
    have := seg_le pf (g0 true n.val) n.val
    step with nu_loop1 pf (g0 true n.val + n.val) Z hlp r1 _ hr1 (by simp; omega) as ⟨r2, hr2⟩
    rw [List.append_assoc, seg_app pf _ n.val _ 4 rfl] at hr2
    exact stage_finish D pi K s m hs hk prev hp r2 (seg pf (g0 true n.val) (n.val + 4 * zb true))
      (by simpa [zb] using hr2)

/-- The Shplonk z: the Shplonk quotient. -/
theorem z_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (pf : List U8) (o : ℕ) (P : reference_transcript.Proof) (hq : PG pf o P.shplonk_q)
    (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_shplonk_z_challenge I s P prev ⦃ u s' =>
      u256 u = chal D m.lens.length ∧ R s' (m.step D (seg pf o 2)) ⦄ := by
  unfold reference_transcript.generate_shplonk_z_challenge
  step with after_spec prev as ⟨r0, hr0⟩
  step with rpoint_spec r0 _ hr0 (by simp) _ as ⟨r1, hr1⟩
  rw [hq] at hr1
  exact stage_finish D pi K s m hs hk prev hp r1 _ hr1

end Tx
