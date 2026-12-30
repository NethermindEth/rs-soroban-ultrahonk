import FieldProof.TranscriptCoreOps
import FieldProof.RelCoreOps
/-! Specs of the stages of the core's `generate_transcript` over any `Keccak` that answers from `D` (`Sim`): each round hashes
the previous challenge and the next run of proof words, as `M.step` records. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Rel.Core (FV)

/-- Challenge `k` as a field element has the canonical value `chal D k`. -/
theorem chal_val (D : Slice (Array U8 32#usize)) (k : ℕ) : ((chal D k : ℕ) : F).val = chal D k :=
  ZMod.val_natCast_of_lt (chal_lt D k)

@[simp] theorem hash_lens (m : M) (x : List U8) : (m.hash x).lens.length = m.lens.length + 1 := by
  simp [M.hash]

@[simp] theorem step_lens (D : Slice (Array U8 32#usize)) (m : M) (x : List U8) :
    (m.step D x).lens.length = m.lens.length + 1 := by
  simp [M.step]

/-- `round_challenge` takes one model step. -/
theorem round_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ)
    (m : M) (hs : R s m) (hk : m.lens.length < 64) (prev : Array U32 9#usize)
    (hp : FV prev (chal D (m.lens.length - 1) : F)) (words : Slice U8) (hw : words.length ≤ 1536) :
    ultrahonk_core.transcript.round_challenge I s prev words ⦃ f s' =>
      FV f (chal D m.lens.length : F) ∧ R s' (m.step D words.val) ⦄ := by
  apply spec_mono (round_challenge_spec D pi K s m hs hk prev _ hp words hw)
  rintro ⟨f, s'⟩ ⟨hf, hs'⟩
  refine ⟨hf, ?_⟩
  rw [chal_val] at hs'
  exact hs'

/-- `rehash` takes one model step with no words. -/
theorem rehash_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ)
    (m : M) (hs : R s m) (hk : m.lens.length < 64) (prev : Array U32 9#usize)
    (hp : FV prev (chal D (m.lens.length - 1) : F)) :
    ultrahonk_core.transcript.rehash I s prev ⦃ f s' =>
      FV f (chal D m.lens.length : F) ∧ R s' (m.step D []) ⦄ := by
  apply spec_mono (rehash_spec D pi K s m hs hk prev _ hp)
  rintro ⟨f, s'⟩ ⟨hf, hs'⟩
  refine ⟨hf, ?_⟩
  rw [chal_val] at hs'
  simpa [M.step] using hs'

/-- `Words::take` of `c` words at word `o` of `pf`. -/
theorem take_at (pf : List U8) (o : ℕ) (w : Slice U8) (hw : w.val = pf.drop (32 * o))
    (c : Usize) (h : 32 * (o + c.val) ≤ pf.length) :
    ultrahonk_core.transcript.Words.take w c ⦃ head tail =>
      head.val = seg pf o c.val ∧ head.length ≤ 32 * c.val ∧
        tail.val = pf.drop (32 * (o + c.val)) ⦄ := by
  have hl : 32 * c.val ≤ w.length := by
    have : w.length = w.val.length := rfl
    rw [this, hw, List.length_drop]; omega
  apply spec_mono (take_spec w c hl)
  rintro ⟨head, tail⟩ ⟨h1, h2⟩
  refine ⟨by rw [h1, hw]; rfl, ?_, by rw [h2, hw, List.drop_drop]; congr 1; ring⟩
  have : head.length = head.val.length := rfl
  rw [this, h1, List.length_take]; omega

theorem point_eq : ultrahonk_core.transcript.POINT = ok 2#usize := by
  unfold ultrahonk_core.transcript.POINT ultrahonk_core.types.GROUP_ELEMENT_SIZE
    ultrahonk_core.types.FIELD_ELEMENT_SIZE
  rfl

theorem pps_eq : ultrahonk_core.types.PAIRING_POINTS_SIZE = 8#usize := by
  unfold ultrahonk_core.types.PAIRING_POINTS_SIZE; rfl

/-- η and the ROM gamma: the first hash, of the key hash, the public inputs and the first
`a0 zk` words, then a hash of η. -/
theorem eta_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ)
    (m : M) (hs : R s m) (hm : m.log.length ≤ 2048 * m.lens.length)
    (hk : m.lens.length + 1 < 64) (zk : Bool) (pf : List U8) (w : Slice U8) (hw : w.val = pf)
    (hpf : 32 * a0 zk ≤ pf.length) (vk : Array U32 9#usize) (V : F) (hv : FV vk V) :
    ultrahonk_core.transcript.generate_eta_challenge I s zk w vk ⦃ er s' w' =>
      FV er.1 (chal D m.lens.length : F) ∧ FV er.2 (chal D (m.lens.length + 1) : F) ∧
      R s' ((m.hash (be32 V.val ++ pi.val ++ seg pf 0 (a0 zk))).step D []) ∧
      w'.val = pf.drop (32 * a0 zk) ⦄ := by
  unfold ultrahonk_core.transcript.generate_eta_challenge
  simp only [point_eq, pps_eq, bind_ok]
  have ha0 : a0 zk = 14 + 2 * zb zk := rfl
  cases zk <;> simp only [ite_true, ite_false, Bool.false_eq_true, bind_ok] <;>
    simp only [zb, ite_true, ite_false, Bool.false_eq_true] at ha0 <;> norm_num at ha0 <;>
    rw [ha0] at hpf ⊢
  all_goals
    step as ⟨i, hi⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with take_at pf 0 w (by simp [hw]) i3 (by scalar_tac) as ⟨tail, w1, ht1, ht2, ht3⟩
    step with to_bytes_spec vk V hv as ⟨a, ha⟩
    step with K.first s m hs hm a tail (by scalar_tac) (by omega) as ⟨d, s1, hd, hs1⟩
    subst hd
    step with to_challenge_spec D _ as ⟨eta, heta⟩
    step with rehash_core D pi K s1 _ hs1 (by simp; omega) eta (by simpa using heta) as
      ⟨rom, s2, hrom, hs2⟩
    simp only [hi3, hi, hi2] at ht1 ht3
    norm_num at ht1 ht3
    refine ⟨heta, by simpa using hrom, ?_, by rw [ht3]⟩
    rw [ha, ht1] at hs2
    exact hs2

/-- A stage that hashes the previous challenge and `c` words at word `o`. -/
def Stage (R : κ → M → Prop) (D : Slice (Array U8 32#usize)) (pf : List U8)
    (m : M) (o c : ℕ) (f : Array U32 9#usize) (s' : κ) (w' : Slice U8) : Prop :=
  FV f (chal D m.lens.length : F) ∧ R s' (m.step D (seg pf o c)) ∧
    w'.val = pf.drop (32 * (o + c))

/-- β and γ: the lookup read counts, the lookup read tags and w4, then a hash of β. -/
theorem beta_gamma_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length + 1 < 64)
    (pf : List U8) (o : ℕ) (w : Slice U8) (hw : w.val = pf.drop (32 * o))
    (hpf : 32 * (o + 6) ≤ pf.length) (prev : Array U32 9#usize)
    (hp : FV prev (chal D (m.lens.length - 1) : F)) :
    ultrahonk_core.transcript.generate_beta_gamma_challenges I s w prev ⦃ bg s' w' =>
      FV bg.1 (chal D m.lens.length : F) ∧ FV bg.2 (chal D (m.lens.length + 1) : F) ∧
      R s' ((m.step D (seg pf o 6)).step D []) ∧ w'.val = pf.drop (32 * (o + 6)) ⦄ := by
  unfold ultrahonk_core.transcript.generate_beta_gamma_challenges
  simp only [point_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step with take_at pf o w hw i1 (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
  step with round_core D pi K s m hs (by omega) prev hp x (by scalar_tac) as ⟨beta, s1, hb, hs1⟩
  step with rehash_core D pi K s1 _ hs1 (by simp; omega) beta (by simpa using hb) as
    ⟨gamma, s2, hg, hs2⟩
  simp only [hi1] at hx1 hx3
  norm_num at hx1 hx3
  refine ⟨hb, by simpa using hg, by rw [hx1] at hs2; exact hs2, hx3⟩

theorem noa_eq : ultrahonk_core.types.NUMBER_OF_ALPHAS = ok 30#usize := by
  apply Library.spec_eq
  unfold ultrahonk_core.types.NUMBER_OF_ALPHAS ultrahonk_core.types.NUMBER_OF_SUBRELATIONS
  step*

theorem cpl_eq : ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N = 25#usize := by
  unfold ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N; rfl

/-- The powers of α. -/
theorem alpha_loop (A : F) (alpha : Array U32 9#usize) (ha : FV alpha A) (w : Slice U8)
    (al : Array (Array U32 9#usize) 30#usize) (h0 : FV (al.val[0]!) A) :
    ultrahonk_core.transcript.generate_alpha_challenges_loop w alpha al 1#usize ⦃ w' al' =>
      w' = w ∧ ∀ i < 30, FV (al'.val[i]!) (A ^ (i + 1)) ⦄ := by
  unfold ultrahonk_core.transcript.generate_alpha_challenges_loop
  apply loop.spec_decr_nat (measure := fun st => 30 - st.2.2.val)
    (inv := fun st => st.1 = w ∧ 1 ≤ st.2.2.val ∧ st.2.2.val ≤ 30 ∧
      ∀ i < st.2.2.val, FV (st.2.1.val[i]!) (A ^ (i + 1)))
  · rintro ⟨w1, a, i⟩ ⟨hw1, hi1, hi, ha'⟩
    unfold ultrahonk_core.transcript.generate_alpha_challenges_loop.body
    simp only [noa_eq, bind_ok]
    dsimp only at hw1 hi1 hi ha' ⊢
    split
    · step as ⟨i2, hi2⟩
      step as ⟨f, hf2⟩
      have hfa : FV f (A ^ i.val) := by
        have e : f = a.val[i2.val]! := by rw [hf2, getElem!_pos]
        have := ha' (i.val - 1) (by omega)
        rw [show i.val - 1 + 1 = i.val by omega, show i.val - 1 = i2.val by omega] at this
        rwa [e]
      step with Rel.Core.mul_ff_ss f alpha _ _ hfa ha as ⟨f1, hf1'⟩
      step as ⟨a1, ha1⟩
      step as ⟨i3, hi3⟩
      refine ⟨hw1, by omega, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [ha1]
      by_cases hji : j = i.val
      · subst hji
        rw [get_set_eq _ _ _ (by scalar_tac), pow_succ]
        exact hf1'
      · rw [get_set_ne _ _ _ _ hji]
        exact ha' j (by omega)
    · have : i.val = 30 := by scalar_tac
      simp only [spec_ok, uncurry']
      refine ⟨hw1, fun j hj => ha' j (by omega)⟩
  · exact ⟨rfl, by simp, by simp, fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; simpa using h0⟩

/-- The α challenges: the lookup inverses and z_perm, then the powers of α. -/
theorem alpha_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (pf : List U8) (o : ℕ) (w : Slice U8) (hw : w.val = pf.drop (32 * o))
    (hpf : 32 * (o + 4) ≤ pf.length) (prev : Array U32 9#usize)
    (hp : FV prev (chal D (m.lens.length - 1) : F)) :
    ultrahonk_core.transcript.generate_alpha_challenges I s w prev ⦃ al s' w' =>
      (∀ i < 30, FV (al.val[i]!) ((chal D m.lens.length : F) ^ (i + 1))) ∧
      R s' (m.step D (seg pf o 4)) ∧ w'.val = pf.drop (32 * (o + 4)) ⦄ := by
  unfold ultrahonk_core.transcript.generate_alpha_challenges
  simp only [point_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step with take_at pf o w hw i1 (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
  step with round_core D pi K s m hs (by omega) prev hp x (by scalar_tac) as ⟨alpha, s1, ha, hs1⟩
  unfold ultrahonk_core.field.Fr.zero_array
  simp only [bind_ok]
  step with Rel.Core.clone_v alpha _ ha as ⟨f, hf⟩
  step as ⟨a, haa⟩
  step with alpha_loop _ alpha ha w1 a (by
    have h := get_set_eq (Array.repeat 30#usize ultrahonk_core.field.Fr.ZERO) 0#usize f (by decide)
    simp only [show (0#usize : Usize).val = 0 from rfl] at h
    rw [haa, h]; exact hf) as
    ⟨w2, al, hw2, hal⟩
  simp only [hi1] at hx1 hx3
  norm_num at hx1 hx3
  refine ⟨hal, by rw [hx1] at hs1; exact hs1, by rw [hw2, hx3]⟩

/-- The gate challenges: a hash of the previous challenge `G`, then its squares. -/
theorem gate_loop (G : F) (n : Usize) (hn : 1 ≤ n.val) (gc : Array (Array U32 9#usize) 25#usize)
    (h0 : ∀ j < 25, FV (gc.val[j]!) (if j < 1 then G ^ (2 ^ j) else 0)) :
    ultrahonk_core.transcript.generate_gate_challenges_loop n gc 1#usize ⦃ gc' =>
      ∀ j < 25, FV (gc'.val[j]!) (if j < n.val then G ^ (2 ^ j) else 0) ⦄ := by
  unfold ultrahonk_core.transcript.generate_gate_challenges_loop
  apply loop.spec_decr_nat (measure := fun st => 25 - st.2.val)
    (inv := fun st => 1 ≤ st.2.val ∧ st.2.val ≤ 25 ∧ st.2.val ≤ n.val ∧
      ∀ j < 25, FV (st.1.val[j]!) (if j < st.2.val then G ^ (2 ^ j) else 0))
  · rintro ⟨a, i⟩ ⟨hi1, hi, hin, ha⟩
    unfold ultrahonk_core.transcript.generate_gate_challenges_loop.body
    simp only [cpl_eq]
    dsimp only at hi1 hi hin ha ⊢
    split
    · split
      · step as ⟨i2, hi2⟩
        have hfa : FV (a.val[i2.val]!) (G ^ (2 ^ i2.val)) := by
          have := ha i2.val (by scalar_tac); rwa [ite_eq_left (by scalar_tac)] at this
        step as ⟨f, hf2⟩
        step as ⟨f1, hf2'⟩
        rw [← getElem!_pos] at hf2 hf2'
        rw [← hf2] at hfa
        have hfa' : FV f1 (G ^ (2 ^ i2.val)) := by rw [hf2', ← hf2]; exact hfa
        step with Rel.Core.mul_ff_ss f f1 _ _ hfa hfa' as ⟨f2, hf3⟩
        step as ⟨a1, ha1⟩
        step as ⟨i3, hi3⟩
        refine ⟨by omega, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro j hj
        rw [ha1]
        by_cases hji : j = i.val
        · subst hji
          rw [get_set_eq _ _ _ (by scalar_tac), ite_eq_left (by omega)]
          have e : 2 ^ i.val = 2 ^ i2.val * 2 := by
            rw [← pow_succ]; congr 1; omega
          rw [e, pow_mul, sq]
          exact hf3
        · rw [get_set_ne _ _ _ _ hji]
          have := ha j hj
          by_cases hj' : j < i.val
          · rw [ite_eq_left hj', ite_eq_left (by omega)] at *; assumption
          · rw [ite_eq_right hj', ite_eq_right (by omega)] at *; assumption
      · simp only [spec_ok]
        intro j hj
        have := ha j hj
        have : i.val = 25 := by scalar_tac
        by_cases hj' : j < i.val
        · rw [ite_eq_left hj', ite_eq_left (by scalar_tac)] at *; assumption
        · omega
    · simp only [spec_ok]
      intro j hj
      have : i.val = n.val := by scalar_tac
      rw [← this]; exact ha j hj
  · exact ⟨by simp, by simp, by simpa using hn, h0⟩

/-- `Fr::zero_array` holds zeros. -/
theorem zero_array_v (N : Usize) :
    ultrahonk_core.field.Fr.zero_array N ⦃ a => ∀ j < N.val, FV (a.val[j]!) 0 ⦄ := by
  unfold ultrahonk_core.field.Fr.zero_array
  simp only [spec_ok]
  intro j hj
  simp [Array.repeat, getElem!_pos, hj, Rel.Core.zero_v]

/-- The gate challenges: a hash of the previous challenge, then squares below `log_n`. -/
theorem gate_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (prev : Array U32 9#usize) (hp : FV prev (chal D (m.lens.length - 1) : F)) (n : Usize)
    (hn : 1 ≤ n.val) :
    ultrahonk_core.transcript.generate_gate_challenges I s prev n ⦃ gc s' =>
      (∀ j < 25, FV (gc.val[j]!) (if j < n.val then (chal D m.lens.length : F) ^ (2 ^ j) else 0)) ∧
      R s' (m.step D []) ⦄ := by
  unfold ultrahonk_core.transcript.generate_gate_challenges
  step with zero_array_v as ⟨z, hz⟩
  step with rehash_core D pi K s m hs hk prev hp as ⟨f, s1, hf, hs1⟩
  step as ⟨a, ha⟩
  step with gate_loop (chal D m.lens.length : F) n hn a (by
    intro j hj
    rw [ha]
    by_cases hj0 : j = 0
    · subst hj0
      have h := get_set_eq z 0#usize f (by decide)
      simp only [show (0#usize : Usize).val = 0 from rfl] at h
      simp only [ite_eq_left (show 0 < 1 by omega), pow_zero, pow_one]
      rw [h]; exact hf
    · rw [get_set_ne _ _ _ _ (by simpa using hj0), ite_eq_right (by omega)]
      exact hz j hj) as ⟨gc, hgc⟩
  exact ⟨hgc, hs1⟩

theorem noe_eq : ultrahonk_core.types.NUMBER_OF_ENTITIES = 41#usize := by
  unfold ultrahonk_core.types.NUMBER_OF_ENTITIES; rfl

theorem noez_eq : ultrahonk_core.types.NUMBER_OF_ENTITIES_ZK = ok 42#usize := by
  apply Library.spec_eq
  unfold ultrahonk_core.types.NUMBER_OF_ENTITIES_ZK ultrahonk_core.types.NUMBER_OF_ENTITIES
    ultrahonk_core.types.NUM_MASKING_POLYNOMIALS
  step*

theorem sat_sub_val (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val]
  simp only [BitVec.toNat_ofNat]
  simp only [Nat.zero_max]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt)

theorem le_eq : ultrahonk_core.types.LIBRA_EVALUATIONS = 4#usize := by
  unfold ultrahonk_core.types.LIBRA_EVALUATIONS; rfl

section stages
variable (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ) (m : M)
  (hs : R s m) (hk : m.lens.length < 64) (pf : List U8) (o : ℕ) (w : Slice U8)
  (hw : w.val = pf.drop (32 * o)) (prev : Array U32 9#usize)
  (hp : FV prev (chal D (m.lens.length - 1) : F))
include K hs hk hw hp

/-- The Libra challenge: the first Libra commitment and the Libra sum. -/
theorem libra_core (hpf : 32 * (o + 3) ≤ pf.length) :
    ultrahonk_core.transcript.generate_libra_challenge I s w prev ⦃ f s' w' =>
      Stage R D pf m o 3 f s' w' ⦄ := by
  unfold ultrahonk_core.transcript.generate_libra_challenge
  simp only [point_eq, bind_ok]
  step as ⟨i1, hi1⟩
  step with take_at pf o w hw i1 (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
  step with round_core D pi K s m hs hk prev hp x (by scalar_tac) as ⟨f, s1, hf, hs1⟩
  simp only [hi1] at hx1 hx3
  norm_num at hx1 hx3
  exact ⟨hf, by rw [hx1] at hs1; exact hs1, hx3⟩

/-- ρ: the evaluations, and for a ZK proof the Gemini masking evaluation, the Libra
evaluation and two Libra commitments. -/
theorem rho_core (zk : Bool) (hpf : 32 * (o + rholen zk) ≤ pf.length) :
    ultrahonk_core.transcript.generate_rho_challenge I s zk w prev ⦃ f s' w' =>
      Stage R D pf m o (rholen zk) f s' w' ⦄ := by
  unfold ultrahonk_core.transcript.generate_rho_challenge
  have hr : rholen zk = 41 + 6 * zb zk := rfl
  cases zk <;> simp only [zb, ite_true, ite_false, Bool.false_eq_true] at hr <;> norm_num at hr <;>
    rw [hr] at hpf ⊢ <;> simp only [ite_true, ite_false, Bool.false_eq_true, noez_eq, noe_eq,
      point_eq, bind_ok]
  · step with take_at pf o w hw 41#usize (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
    step with round_core D pi K s m hs hk prev hp x (by scalar_tac) as ⟨f, s1, hf, hs1⟩
    exact ⟨hf, by rw [hx1] at hs1; exact hs1, hx3⟩
  · step as ⟨i1, hi1⟩
    step as ⟨i3, hi3⟩
    step as ⟨c, hc⟩
    step with take_at pf o w hw c (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
    step with round_core D pi K s m hs hk prev hp x (by scalar_tac) as ⟨f, s1, hf, hs1⟩
    simp only [hc, hi1, hi3] at hx1 hx3
    norm_num at hx1 hx3
    exact ⟨hf, by rw [hx1] at hs1; exact hs1, hx3⟩

/-- Gemini r: the `log_n - 1` fold commitments. -/
theorem gemini_core (n : Usize) (hn : n.val ≤ 25) (hpf : 32 * (o + 2 * (n.val - 1)) ≤ pf.length) :
    ultrahonk_core.transcript.generate_gemini_r_challenge I s w prev n ⦃ f s' w' =>
      Stage R D pf m o (2 * (n.val - 1)) f s' w' ⦄ := by
  unfold ultrahonk_core.transcript.generate_gemini_r_challenge
  simp only [point_eq, bind_ok, lift]
  have hsv := sat_sub_val n 1#usize
  have hb2 : (2#usize).val * (core.num.Usize.saturating_sub n 1#usize).val ≤ Usize.max := by
    rw [hsv]; scalar_tac
  step as ⟨i2, hi2⟩
  step with take_at pf o w hw i2 (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
  step with round_core D pi K s m hs hk prev hp x (by scalar_tac) as ⟨f, s1, hf, hs1⟩
  have e : i2.val = 2 * (n.val - 1) := by rw [hi2, hsv]; rfl
  rw [e] at hx1 hx3
  exact ⟨hf, by rw [hx1] at hs1; exact hs1, hx3⟩

/-- Shplonk ν: the `log_n` Gemini evaluations, and for a ZK proof four Libra evaluations. -/
theorem nu_core (zk : Bool) (n : Usize) (hn : n.val ≤ 25)
    (hpf : 32 * (o + (n.val + 4 * zb zk)) ≤ pf.length) :
    ultrahonk_core.transcript.generate_shplonk_nu_challenge I s zk w prev n ⦃ f s' w' =>
      Stage R D pf m o (n.val + 4 * zb zk) f s' w' ⦄ := by
  unfold ultrahonk_core.transcript.generate_shplonk_nu_challenge
  have hz : 4 * zb zk = (if zk then 4#usize else 0#usize).val := by cases zk <;> rfl
  have hmask : (if zk then ok ultrahonk_core.types.LIBRA_EVALUATIONS else ok 0#usize : Result Usize) =
      ok (if zk then 4#usize else 0#usize) := by cases zk <;> simp [le_eq]
  rw [hmask]; simp only [bind_ok]
  rw [hz] at hpf ⊢
  have hb : (if zk then 4#usize else 0#usize).val ≤ 4 := by cases zk <;> decide
  step as ⟨i, hi⟩
  step with take_at pf o w hw i (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
  step with round_core D pi K s m hs hk prev hp x (by scalar_tac) as ⟨f, s1, hf, hs1⟩
  rw [hi] at hx1 hx3
  exact ⟨hf, by rw [hx1] at hs1; exact hs1, hx3⟩

/-- Shplonk z: the Shplonk quotient. -/
theorem z_core (hpf : 32 * (o + 2) ≤ pf.length) :
    ultrahonk_core.transcript.generate_shplonk_z_challenge I s w prev ⦃ f s' w' =>
      Stage R D pf m o 2 f s' w' ⦄ := by
  unfold ultrahonk_core.transcript.generate_shplonk_z_challenge
  simp only [point_eq, bind_ok]
  step with take_at pf o w hw 2#usize (by scalar_tac) as ⟨x, w1, hx1, hx2, hx3⟩
  step with round_core D pi K s m hs hk prev hp x (by scalar_tac) as ⟨f, s1, hf, hs1⟩
  exact ⟨hf, by rw [hx1] at hs1; exact hs1, hx3⟩

end stages

end Tx
