import FieldProof.TranscriptRefOps
import FieldProof.TranscriptCore
/-! Specs of the stages of develop's `generate_transcript` (`src/reference_transcript.rs`)
over any `Keccak` that answers from `D` (`Sim`): each round hashes the previous challenge and the decoded elements, whose
encodings are the next run of proof words, as `M.step` records. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Claims (U4)

/-- Words `o .. o + a` then words `o2 .. o2 + b`, with `o2 = o + a`. -/
theorem seg_app (pf : List U8) (o a o2 b : ℕ) (h : o2 = o + a) :
    seg pf o a ++ seg pf o2 b = seg pf o (a + b) := by
  subst h; exact seg_append pf o a b

theorem seg_app' (pf : List U8) (o a o2 b : ℕ) (h : o2 = o + a) (l : List U8) :
    seg pf o a ++ (seg pf o2 b ++ l) = seg pf o (a + b) ++ l := by
  rw [← List.append_assoc, seg_app pf o a o2 b h]

theorem seg_le (pf : List U8) (o c : ℕ) : (seg pf o c).length ≤ 32 * c := seg_length_le pf o c

theorem rv_chal (D : Slice (Array U8 32#usize)) (x : U4) (k : ℕ) (h : u256 x = chal D k) :
    RV x (chal D k : F) := ⟨by rw [h]; exact chal_lt D k, by rw [h]⟩

theorem rv_zero (x : U4) (h : u256 x = 0) : RV x 0 :=
  ⟨by rw [h]; unfold r; norm_num, by rw [h]; simp⟩

theorem rv_mul (x y z : U4) (a b : F) (hx : RV x a) (hy : RV y b)
    (hz : u256 z = u256 x * u256 y % r) : RV z (a * b) :=
  ⟨by rw [hz]; exact Nat.mod_lt _ (by unfold r; norm_num),
    by rw [hz, Sumcheck.cast_mod, Nat.cast_mul, hx.2, hy.2]⟩

/-- A round after `prev` with content `x` takes one model step. -/
theorem stage_finish (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) (r : reference_transcript.Round)
    (x : List U8) (hr : RR r (be32 (u256 prev) ++ x)) :
    reference_transcript.Round.challenge I r s ⦃ u s' =>
      u256 u = chal D m.lens.length ∧ R s' (m.step D x) ⦄ := by
  rw [hp] at hr
  exact rchallenge_spec D pi K s m hs hk r _ hr

/-- The pairing-point limbs: words `0 .. 8`. -/
theorem eta_loop (pf : List U8) (P : reference_transcript.Proof)
    (hP : ∀ k < 8, PW pf k (P.pairing_point_object.val[k]!)) (t : reference_transcript.Round)
    (ht : RR t []) :
    reference_transcript.generate_eta_challenge_loop P t 0#usize ⦃ P' t' =>
      P' = P ∧ RR t' (seg pf 0 8) ⦄ := by
  unfold reference_transcript.generate_eta_challenge_loop
  apply loop.spec_decr_nat (measure := fun st => 8 - st.2.val)
    (inv := fun st => st.2.val ≤ 8 ∧ RR st.1 (seg pf 0 st.2.val))
  · rintro ⟨q, i⟩ ⟨hi, hq⟩
    unfold reference_transcript.generate_eta_challenge_loop.body
    simp only [reference_transcript.PAIRING_POINTS_SIZE]
    dsimp only at hi hq ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨u, hu⟩
      step with rfr_spec q _ hq (by have := seg_le pf 0 i.val; omega) u as ⟨q1, hq1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      have e := hP i.val hi8
      rw [hu, ← getElem!_pos] at hq1
      rw [e, seg_app pf 0 i.val i.val 1 (by omega)] at hq1
      rw [hi1]; exact hq1
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok, uncurry']
      refine ⟨by simp, ?_⟩
      rw [← this]; exact hq
  · exact ⟨by simp, by simpa using ht⟩

/-- η and the ROM gamma: the first hash, of the key hash, the public inputs and the first
`a0 zk` words, then a hash of η. -/
theorem eta_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ)
    (m : M) (hs : R s m) (hm : m.log.length ≤ 2048 * m.lens.length)
    (hk : m.lens.length + 1 < 64) (zk : Bool) (n : ℕ) (pf : List U8)
    (P : reference_transcript.Proof) (hP : PP zk n pf P) (vk : U4) :
    reference_transcript.generate_eta_challenge I s P pi vk ⦃ er s' =>
      u256 er.1 = chal D m.lens.length ∧ u256 er.2 = chal D (m.lens.length + 1) ∧
      R s' ((m.hash (be32 (u256 vk) ++ pi.val ++ seg pf 0 (a0 zk))).step D []) ⦄ := by
  obtain ⟨hppo, hw1, hw2, hw3, -, -, -, -, -, -, -, -, -, -, hz⟩ := hP
  unfold reference_transcript.generate_eta_challenge
  step with new_spec as ⟨t, ht⟩
  step with eta_loop pf P hppo t ht as ⟨P1, t1, hP1, ht1⟩
  subst hP1
  have h8 := seg_le pf 0 8
  have hpre : (match P1.zk with
      | none => ok t1
      | some zk => reference_transcript.Round.point t1 zk.gemini_masking_poly)
        ⦃ t2 => RR t2 (seg pf 0 (8 + 2 * zb zk)) ⦄ := by
    cases hZ : P1.zk with
    | none =>
      rw [hZ] at hz; subst hz
      simpa [zb] using ht1
    | some Z =>
      rw [hZ] at hz
      obtain ⟨hzt, hgm, -⟩ := hz
      subst hzt
      apply spec_mono (rpoint_spec t1 _ ht1 (by omega) Z.gemini_masking_poly)
      intro t2 ht2
      rw [hgm, seg_app pf 0 8 8 2 rfl] at ht2
      simpa [zb] using ht2
  apply spec_bind hpre
  intro t2 ht2
  have hz2 : zb zk ≤ 1 := by unfold zb; split <;> omega
  have := seg_le pf 0 (8 + 2 * zb zk)
  step with rpoint_spec t2 _ ht2 (by omega) P1.w1 as ⟨t3, ht3⟩
  rw [hw1, seg_app pf 0 _ _ 2 (by omega)] at ht3
  have := seg_le pf 0 (8 + 2 * zb zk + 2)
  step with rpoint_spec t3 _ ht3 (by omega) P1.w2 as ⟨t4, ht4⟩
  rw [hw2, seg_app pf 0 _ _ 2 (by omega)] at ht4
  have := seg_le pf 0 (8 + 2 * zb zk + 2 + 2)
  step with rpoint_spec t4 _ ht4 (by omega) P1.w3 as ⟨t5, ht5⟩
  rw [hw3, seg_app pf 0 _ _ 2 (by omega),
    show 8 + 2 * zb zk + 2 + 2 + 2 = a0 zk by simp only [a0]; omega] at ht5
  step with encode_spec vk as ⟨a, ha⟩
  have hal := RR_le t5 _ ht5
  step as ⟨av, hav⟩
  have hav' : av.val = be32 (u256 vk) := by rw [hav, ← ha]; simp [Array.to_slice]
  have hpb := K.small s m hs
  have ha32 : av.val.length = 32 := by rw [hav', be32_length]
  step with extend_spec (alloc.vec.Vec.new U8) av (by
    show 0 + av.val.length ≤ _
    rw [ha32]; scalar_tac) as ⟨v0, hv0⟩
  have hv0' : v0.val = be32 (u256 vk) := by rw [hv0, hav']; exact List.nil_append _
  have hv0l : v0.val.length = 32 := by rw [hv0', be32_length]
  step with extend_spec v0 pi (by rw [hv0l]; clear hv0' hv0 hav hav'; scalar_tac) as ⟨v1, hv1⟩
  step as ⟨x, hx, hxl⟩
  have hxc : x.val = seg pf 0 (a0 zk) := by
    rw [hx, ← ht5.2]
    simp [List.slice, Array.to_slice]
  have hxs : x.length ≤ 2000 := by
    have := seg_le pf 0 (a0 zk)
    have hxv : x.length = x.val.length := rfl
    have : a0 zk ≤ 16 := by unfold a0 zb; split <;> omega
    rw [hxv, hxc]; omega
  have hv1l : v1.val.length = 32 + pi.length := by
    rw [hv1, hv0', List.length_append, be32_length]
  step with extend_spec v1 x (by rw [hv1l]; clear hv0' hv0 hv1 hav hav' hx hxc; scalar_tac) as ⟨v2, hv2⟩
  have hv2v : (alloc.vec.Vec.deref v2).val = be32 (u256 vk) ++ pi.val ++ seg pf 0 (a0 zk) := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
    rw [hv2, hv1, hv0', hxc]
  have hv2l : (alloc.vec.Vec.deref v2).length ≤ pi.length + 2048 := by
    have e : (alloc.vec.Vec.deref v2).length = v2.val.length := by
      simp [alloc.vec.Vec.deref, Slice.length]
    have : x.val.length = x.length := rfl
    rw [e, hv2, List.length_append, hv1l]; omega
  step with hash_to_fr_of I _ D _ s _ (K.long s m hs hm _ hv2l (by omega)) as ⟨eta, s1, heta, hs1⟩
  rw [hv2v] at hs1
  step with encode_spec eta as ⟨b, hb⟩
  step as ⟨bs, hbs⟩
  have hbsv : bs.val = be32 (chal D m.lens.length) := by
    rw [hbs, ← heta, ← hb]; simp [Array.to_slice]
  step with hash_to_fr_of I _ D _ s1 bs (K.hash s1 _ hs1 bs (by
    have : bs.length = bs.val.length := rfl
    rw [this, hbsv]; simp) (by simp; omega)) as ⟨rom, s2, hrom, hs2⟩
  refine ⟨heta, by simpa using hrom, ?_⟩
  rw [hbsv] at hs2
  simpa [M.step, M.hash] using hs2

/-- β and γ: the lookup read counts, the lookup read tags and w4, then a hash of β. -/
theorem beta_gamma_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length + 1 < 64)
    (pf : List U8) (o : ℕ) (P : reference_transcript.Proof)
    (h1 : PG pf o P.lookup_read_counts) (h2 : PG pf (o + 2) P.lookup_read_tags)
    (h3 : PG pf (o + 4) P.w4) (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_beta_gamma_challenges I s prev P ⦃ bg s' =>
      u256 bg.1 = chal D m.lens.length ∧ u256 bg.2 = chal D (m.lens.length + 1) ∧
      R s' ((m.step D (seg pf o 6)).step D []) ⦄ := by
  unfold reference_transcript.generate_beta_gamma_challenges
  step with after_spec prev as ⟨r0, hr0⟩
  step with rpoint_spec r0 _ hr0 (by simp) _ as ⟨r1, hr1⟩
  have := seg_le pf o 2
  step with rpoint_spec r1 _ hr1 (by simp) _ as ⟨r2, hr2⟩
  have := seg_le pf (o + 2) 2
  step with rpoint_spec r2 _ hr2 (by simp) _ as ⟨r3, hr3⟩
  rw [h1, h2, h3, List.append_assoc, List.append_assoc, seg_app' pf o 2 (o + 2) 2 rfl,
    seg_app pf o 4 (o + 4) 2 rfl] at hr3
  step with stage_finish D pi K s m hs (by omega) prev hp r3 _ hr3 as ⟨beta, s1, hb, hs1⟩
  step with encode_spec beta as ⟨b, hbe⟩
  step as ⟨bs, hbs⟩
  have hbsv : bs.val = be32 (chal D m.lens.length) := by
    rw [hbs, ← hb, ← hbe]; simp [Array.to_slice]
  step with hash_to_fr_of I _ D _ s1 bs (K.hash s1 _ hs1 bs (by
    have : bs.length = bs.val.length := rfl
    rw [this, hbsv]; simp) (by simp; omega)) as ⟨g, s2, hg, hs2⟩
  refine ⟨hb, by simpa using hg, ?_⟩
  rw [hbsv] at hs2
  simpa [M.step] using hs2

/-- The relation parameters: η and the ROM gamma, then β and γ. -/
theorem relparams_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (hs : R s ⟨[], []⟩) (zk : Bool) (n : ℕ) (pf : List U8)
    (P : reference_transcript.Proof) (hP : PP zk n pf P) (vk : U4) :
    reference_transcript.generate_relation_parameters_challenges I s P pi vk ⦃ rp s' =>
      u256 rp.eta = chal D 0 ∧ u256 rp.rom_logup_gamma = chal D 1 ∧
      u256 rp.beta = chal D 2 ∧ u256 rp.gamma = chal D 3 ∧
      R s' ((((⟨[], []⟩ : M).hash (be32 (u256 vk) ++ pi.val ++ seg pf 0 (a0 zk))).step D
        []).step D (seg pf (a0 zk) 6) |>.step D []) ⦄ := by
  have hP' := hP
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := hP'
  unfold reference_transcript.generate_relation_parameters_challenges
  step with eta_ref D pi K s ⟨[], []⟩ hs (by simp) (by simp) zk n pf P hP vk as
    ⟨eta, rom, s1, he1, he2, hs1⟩
  step with beta_gamma_ref D pi K s1 _ hs1 (by simp [M.step, M.hash]) pf (a0 zk) P h1 h2 h3 rom
    (by simpa [M.step, M.hash] using he2) as ⟨beta, gamma, s2, hb1, hb2, hs2⟩
  step with Claims.zero_spec as ⟨z, hz⟩
  refine ⟨by simpa using he1, by simpa using he2, by simpa [M.step, M.hash] using hb1,
    by simpa [M.step, M.hash] using hb2, hs2⟩

/-- The powers of α. -/
theorem alpha_loop_ref (alpha : U4) (A : F) (ha : RV alpha A)
    (al : Array U4 30#usize) (h0 : RV (al.val[0]!) A) :
    reference_transcript.generate_alpha_challenges_loop alpha al 1#usize ⦃ res =>
      ∀ i < 30, RV (res.val[i]!) (A ^ (i + 1)) ⦄ := by
  unfold reference_transcript.generate_alpha_challenges_loop
  apply loop.spec_decr_nat (measure := fun st => 30 - st.2.val)
    (inv := fun st => 1 ≤ st.2.val ∧ st.2.val ≤ 30 ∧
      ∀ i < st.2.val, RV (st.1.val[i]!) (A ^ (i + 1)))
  · rintro ⟨a, i⟩ ⟨hi1, hi, ha'⟩
    unfold reference_transcript.generate_alpha_challenges_loop.body
    simp only [reference_transcript.NUMBER_OF_ALPHAS]
    dsimp only at hi1 hi ha' ⊢
    split
    · step as ⟨i2, hi2⟩
      step as ⟨f, hf2⟩
      have hfa : RV f (A ^ i.val) := by
        have e : f = a.val[i2.val]! := by rw [hf2, getElem!_pos]
        have := ha' (i.val - 1) (by omega)
        rw [show i.val - 1 + 1 = i.val by omega, show i.val - 1 = i2.val by omega] at this
        rwa [e]
      step with Library.mul_mod_spec f alpha as ⟨f1, hf1'⟩
      step as ⟨a1, ha1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [ha1]
      by_cases hji : j = i.val
      · subst hji
        rw [get_set_eq _ _ _ (by scalar_tac), pow_succ]
        exact rv_mul _ _ _ _ _ hfa ha hf1'
      · rw [get_set_ne _ _ _ _ hji]
        exact ha' j (by omega)
    · have : i.val = 30 := by scalar_tac
      simp only [spec_ok]
      exact fun j hj => ha' j (by omega)
  · exact ⟨by simp, by simp, fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; simpa using h0⟩

theorem repeat_get {α : Type} [Inhabited α] (N : Usize) (x : α) (j : ℕ) (hj : j < N.val) :
    (Array.repeat N x).val[j]! = x := by
  simp [Array.repeat, getElem!_pos, hj]

/-- The α challenges: the lookup inverses and z_perm, then the powers of α. -/
theorem alpha_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (pf : List U8) (o : ℕ) (P : reference_transcript.Proof)
    (h1 : PG pf o P.lookup_inverses) (h2 : PG pf (o + 2) P.z_perm) (prev : U4)
    (hp : u256 prev = chal D (m.lens.length - 1)) :
    reference_transcript.generate_alpha_challenges I s prev P ⦃ al s' =>
      (∀ i < 30, RV (al.val[i]!) ((chal D m.lens.length : F) ^ (i + 1))) ∧
      R s' (m.step D (seg pf o 4)) ⦄ := by
  unfold reference_transcript.generate_alpha_challenges
  step with after_spec prev as ⟨r0, hr0⟩
  step with rpoint_spec r0 _ hr0 (by simp) _ as ⟨r1, hr1⟩
  have := seg_le pf o 2
  step with rpoint_spec r1 _ hr1 (by simp) _ as ⟨r2, hr2⟩
  rw [h1, h2, List.append_assoc, seg_app pf o 2 (o + 2) 2 rfl] at hr2
  step with stage_finish D pi K s m hs hk prev hp r2 _ hr2 as ⟨alpha, s1, ha, hs1⟩
  step with Claims.zero_spec as ⟨z, hz⟩
  step as ⟨a, haa⟩
  have hra := rv_chal D alpha _ ha
  step with alpha_loop_ref alpha _ hra a (by
    have h := get_set_eq (Array.repeat 30#usize z) 0#usize alpha (by decide)
    simp only [show (0#usize : Usize).val = 0 from rfl] at h
    rw [haa, h]; exact hra) as ⟨al, hal⟩
  exact ⟨hal, hs1⟩

/-- The gate challenges: squares below `n`, zeros above. -/
theorem gate_loop_ref (G : F) (n : Usize) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 25)
    (gc : Array U4 25#usize)
    (h0 : ∀ j < 25, RV (gc.val[j]!) (if j < 1 then G ^ (2 ^ j) else 0)) :
    reference_transcript.generate_gate_challenges_loop gc n 1#usize ⦃ gc' =>
      ∀ j < 25, RV (gc'.val[j]!) (if j < n.val then G ^ (2 ^ j) else 0) ⦄ := by
  unfold reference_transcript.generate_gate_challenges_loop
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.val)
    (inv := fun st => 1 ≤ st.2.val ∧ st.2.val ≤ n.val ∧
      ∀ j < 25, RV (st.1.val[j]!) (if j < st.2.val then G ^ (2 ^ j) else 0))
  · rintro ⟨a, i⟩ ⟨hi1, hi, ha⟩
    unfold reference_transcript.generate_gate_challenges_loop.body
    dsimp only at hi1 hi ha ⊢
    split
    · step as ⟨i2, hi2⟩
      step as ⟨f, hf2⟩
      step as ⟨f', hf2'⟩
      have hfa : RV f (G ^ (2 ^ i2.val)) := by
        have := ha i2.val (by scalar_tac)
        rw [ite_eq_left (by omega)] at this
        rw [hf2, ← getElem!_pos]; exact this
      have hfa' : RV f' (G ^ (2 ^ i2.val)) := by
        have := ha i2.val (by scalar_tac)
        rw [ite_eq_left (by omega)] at this
        rw [hf2', ← getElem!_pos]; exact this
      step with Library.mul_mod_spec f f' as ⟨g, hg⟩
      step as ⟨a1, ha1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, by scalar_tac, ?_, by scalar_tac⟩
      intro j hj
      rw [ha1]
      by_cases hji : j = i.val
      · subst hji
        rw [get_set_eq _ _ _ (by scalar_tac), ite_eq_left (by omega)]
        have e : G ^ (2 ^ i.val) = G ^ (2 ^ i2.val) * G ^ (2 ^ i2.val) := by
          rw [← pow_add, ← two_mul, ← pow_succ']; congr 2; omega
        rw [e]
        exact rv_mul _ _ _ _ _ hfa hfa' hg
      · rw [get_set_ne _ _ _ _ hji]
        have := ha j hj
        by_cases hjl : j < i.val
        · rw [ite_eq_left hjl, ite_eq_left (by omega)] at *; assumption
        · rw [ite_eq_right hjl, ite_eq_right (by omega)] at *; assumption
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      intro j hj
      rw [← this]; exact ha j hj
  · exact ⟨by simp, by simpa using hn1, h0⟩

/-- The gate challenges: a hash of the previous challenge, then squares below `log_n`. -/
theorem gate_ref (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R)
    (s : κ) (m : M) (hs : R s m) (hk : m.lens.length < 64)
    (prev : U4) (hp : u256 prev = chal D (m.lens.length - 1)) (n : Usize) (hn1 : 1 ≤ n.val)
    (hn : n.val ≤ 25) :
    reference_transcript.generate_gate_challenges I s prev n ⦃ gc s' =>
      (∀ j < 25, RV (gc.val[j]!)
        (if j < n.val then (chal D m.lens.length : F) ^ (2 ^ j) else 0)) ∧
      R s' (m.step D []) ⦄ := by
  unfold reference_transcript.generate_gate_challenges
  step with Claims.zero_spec as ⟨z, hz⟩
  step with encode_spec prev as ⟨b, hb⟩
  step as ⟨bs, hbs⟩
  have hbsv : bs.val = be32 (chal D (m.lens.length - 1)) := by
    rw [hbs, ← hp, ← hb]; simp [Array.to_slice]
  step with hash_to_fr_of I _ D _ s bs (K.hash s m hs bs (by
    have : bs.length = bs.val.length := rfl
    rw [this, hbsv]; simp) hk) as ⟨g, s2, hg, hs2⟩
  step as ⟨a2, ha2⟩
  have he : (if n < reference_transcript.CONST_PROOF_SIZE_LOG_N then ok n
      else ok reference_transcript.CONST_PROOF_SIZE_LOG_N : Result Usize) = ok n := by
    split
    · rfl
    · have : n.val = 25 := by
        simp only [reference_transcript.CONST_PROOF_SIZE_LOG_N] at *; scalar_tac
      congr 1; exact UScalar.eq_of_val_eq (by
        rw [this]; unfold reference_transcript.CONST_PROOF_SIZE_LOG_N; rfl)
  rw [he, bind_ok]
  have hrg := rv_chal D g _ hg
  step with gate_loop_ref _ n hn1 hn a2 (by
    intro j hj
    rw [ha2]
    by_cases hj0 : j = 0
    · subst hj0
      have h := get_set_eq (Array.repeat 25#usize z) 0#usize g (by decide)
      simp only [show (0#usize : Usize).val = 0 from rfl] at h
      rw [h]; simpa using hrg
    · rw [get_set_ne _ _ _ _ hj0, repeat_get _ _ _ hj, ite_eq_right (by omega)]
      exact rv_zero z hz) as ⟨gc, hgc⟩
  refine ⟨hgc, ?_⟩
  rw [hbsv] at hs2
  simpa [M.step] using hs2

end Tx
