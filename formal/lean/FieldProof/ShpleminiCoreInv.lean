import FieldProof.ShpleminiCoreOps
/-! The squares, the opening denominators and their checked batch inverse in
`ultrahonk_core::shplemini`, on a `HostLog`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- The core's inputs hold the model's: every `Fr` the stage reads is reduced and holds the
model's field element, and every point the stage reads is the model's. -/
structure Rep (s : Scalars) (p : Points) (pf : ultrahonk_core.proof.Proof host_log.Bytes64)
    (vk : Array host_log.Bytes64 28#usize) (tp : ultrahonk_core.types.Transcript) : Prop where
  zk : s.zk = pf.zk.isSome
  e : ∀ k < 41, FV (pf.sumcheck_evaluations.val[k]!) (s.e k)
  a : ∀ k < 25, FV (pf.gemini_a_evaluations.val[k]!) (s.a k)
  u : ∀ k < 25, FV (tp.sumcheck_u_challenges.val[k]!) (s.u k)
  rho : FV tp.rho s.rho
  R : FV tp.gemini_r s.R
  nu : FV tp.shplonk_nu s.nu
  z : FV tp.shplonk_z s.z
  q : pf.shplonk_q = p.q
  kzg : pf.kzg_quotient = p.kzg
  vk : ∀ k < 28, vk.val[k]! = p.vk k
  w0 : pf.w1 = p.wit 0
  w1 : pf.w2 = p.wit 1
  w2 : pf.w3 = p.wit 2
  w3 : pf.w4 = p.wit 3
  w4 : pf.z_perm = p.wit 4
  w5 : pf.lookup_inverses = p.wit 5
  w6 : pf.lookup_read_counts = p.wit 6
  w7 : pf.lookup_read_tags = p.wit 7
  fold : ∀ k < 24, pf.gemini_fold_comms.val[k]! = p.fold k
  zkp : ∀ x, pf.zk = some x → x.gemini_masking_poly = p.mask ∧ FV x.gemini_masking_eval s.me ∧
    (∀ k < 3, x.libra_commitments.val[k]! = p.libra k) ∧ FV x.libra_evaluation s.le ∧
    ∀ k < 4, FV (x.libra_poly_evals.val[k]!) (s.L k)

/-- The first `m` entries of `d` hold `D`. -/
def Pre {N : Usize} (d : Array A9 N) (D : ℕ → F) (m : ℕ) : Prop :=
  ∀ k < m, FV (d.val[k]!) (D k)

theorem Pre.zero {N : Usize} (d : Array A9 N) (D : ℕ → F) : Pre d D 0 := fun _ h => by omega

theorem Pre.mono {N : Usize} {d : Array A9 N} {D : ℕ → F} {m m' : ℕ} (h : Pre d D m)
    (hm : m' ≤ m) : Pre d D m' := fun k hk => h k (by omega)

/-- Writing entry `m` extends the prefix. -/
theorem Pre.set {N : Usize} {d : Array A9 N} {D : ℕ → F} {m : ℕ} (h : Pre d D m) (i : Usize)
    (x : A9) (hi : i.val = m) (hN : m < N.val) (hx : FV x (D m)) :
    Pre (d.set i x) D (m + 1) := by
  intro k hk
  rw [set_get d i x k (by omega)]
  split
  · rename_i e; rw [e, hi]; exact hx
  · exact h k (by omega)

/-- Reading an entry of an `Fr` array. -/
theorem rd_v {N : Usize} (d : Array A9 N) (i : Usize) (x : F) (h : i.val < N.val)
    (hx : FV (d.val[i.val]!) x) : Array.index_usize d i ⦃ y => FV y x ⦄ := by
  rw [index_ok' d i h]; exact (spec_ok _).mpr hx

/-! ### Squares and denominators -/

theorem sq_succ (s : Scalars) (i : ℕ) : sq s (i + 1) = sq s i * sq s i := by
  unfold sq; rw [← pow_add]; congr 1; ring

theorem squares_v (s : Scalars) (g : A9) (hg : FV g s.R) (n : Usize) (hn : n.val ≤ 25)
    (h1 : 1 ≤ n.val) :
    ultrahonk_core.shplemini.compute_squares g n ⦃ q => Pre q (sq s) n.val ⦄ := by
  unfold ultrahonk_core.shplemini.compute_squares ultrahonk_core.field.Fr.zero_array
  simp only [bind_ok]
  step with clone_v g _ hg as ⟨f, hf⟩
  rw [update_ok _ _ _ (by simp)]; simp only [bind_ok]
  unfold ultrahonk_core.shplemini.compute_squares_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => 1 ≤ x.2.val ∧ x.2.val ≤ n.val ∧ Pre x.1 (sq s) x.2.val)
  · rintro ⟨q, i⟩ ⟨hi1, hin, hq⟩
    unfold ultrahonk_core.shplemini.compute_squares_loop.body
    dsimp only at hi1 hin hq ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step as ⟨i1, hi1'⟩
      have hs := hq i1.val (by scalar_tac)
      step with rd_v q i1 _ (by scalar_tac) hs as ⟨f0, hf0⟩
      step with rd_v q i1 _ (by scalar_tac) hs as ⟨f1, hf1⟩
      step with mul_ff_ss f0 f1 _ _ hf0 hf1 as ⟨f2, hf2⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [show i2.val = i.val + 1 by scalar_tac]
      refine hq.set i f2 rfl (by scalar_tac) ?_
      rw [show i.val = i1.val + 1 by scalar_tac, sq_succ]; exact hf2
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rwa [this] at hq
  · refine ⟨by simp, by simpa using h1, ?_⟩
    exact (Pre.zero _ (sq s)).set 0#usize f (by simp) (by simp) (by simpa [sq] using hf)

theorem folds_v (s : Scalars) (d : Array A9 78#usize) (q u : Array A9 25#usize) (n : Usize)
    (hn : n.val ≤ 25) (hs : s.n = n.val) (hd : Pre d (den s) 3) (hq : Pre q (sq s) n.val)
    (hu : Pre u s.u 25) :
    ultrahonk_core.shplemini.fold_denominators d q u n ⦃ d' => Pre d' (den s) (3 + n.val) ⦄ := by
  unfold ultrahonk_core.shplemini.fold_denominators
    ultrahonk_core.shplemini.fold_denominators_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => x.2.val ≤ n.val ∧ Pre x.1 (den s) (3 + x.2.val))
  · rintro ⟨d, i⟩ ⟨hin, hd⟩
    unfold ultrahonk_core.shplemini.fold_denominators_loop.body
    dsimp only at hin hd ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step with rd_v q i _ (by scalar_tac) (hq i.val hlt) as ⟨f0, hf0⟩
      step with rd_v u i _ (by scalar_tac) (hu i.val (by omega)) as ⟨f1, hf1⟩
      step with sub_ss _ f1 _ _ one_v hf1 as ⟨f2, hf2⟩
      step with mul_ff_ss f0 f2 _ _ hf0 hf2 as ⟨f3, hf3⟩
      step with add_os f3 f1 _ _ hf3 hf1 as ⟨f4, hf4⟩
      step as ⟨i1, hi1⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [show 3 + i2.val = 3 + i.val + 1 by scalar_tac]
      exact hd.set i1 f4 (by scalar_tac) (by scalar_tac) (by
        rw [den_fold s i.val (by omega)]; exact hf4)
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rwa [this] at hd
  · exact ⟨by simp, by simpa using hd⟩

theorem pairs_v (s : Scalars) (d : Array A9 78#usize) (z : A9) (q : Array A9 25#usize)
    (n : Usize) (hn : n.val ≤ 25) (h1 : 1 ≤ n.val) (hs : s.n = n.val) (hz : FV z s.z)
    (hd : Pre d (den s) (3 + n.val)) (hq : Pre q (sq s) n.val) :
    ultrahonk_core.shplemini.pair_denominators d z q n ⦃ d' => Pre d' (den s) (foldEnd s) ⦄ := by
  unfold ultrahonk_core.shplemini.pair_denominators
    ultrahonk_core.shplemini.pair_denominators_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => x.2.val + 1 ≤ n.val ∧ Pre x.1 (den s) (3 + n.val + 2 * x.2.val))
  · rintro ⟨d, i⟩ ⟨hin, hd⟩
    unfold ultrahonk_core.shplemini.pair_denominators_loop.body
    dsimp only at hin hd ⊢
    step as ⟨i1, hi1⟩
    split
    · have hlt : i.val + 1 < n.val := by scalar_tac
      have hqi : FV (q.val[i1.val]!) (sq s (i.val + 1)) := by
        rw [show i1.val = i.val + 1 by scalar_tac]; exact hq _ hlt
      step with rd_v q i1 _ (by scalar_tac) hqi as ⟨f0, hf0⟩
      step with sub_ss z f0 _ _ hz hf0 as ⟨f1, hf1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step with rd_v q i1 _ (by scalar_tac) hqi as ⟨f2, hf2⟩
      step with add_ss z f2 _ _ hz hf2 as ⟨f3, hf3⟩
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok, spec_ok]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [show 3 + n.val + 2 * i1.val = 3 + n.val + 2 * i.val + 1 + 1 by scalar_tac]
      refine (hd.set i4 f1 (by scalar_tac) (by scalar_tac) ?_).set i6 f3 (by scalar_tac)
        (by scalar_tac) ?_
      · rw [← hs, den_pos s i.val (by omega)]; exact hf1
      · rw [← hs, den_neg s i.val (by omega)]; exact hf3
    · have : i.val + 1 = n.val := by scalar_tac
      simp only [spec_ok]
      rwa [show 3 + n.val + 2 * i.val = foldEnd s by unfold foldEnd; omega] at hd
  · exact ⟨by simpa using h1, by simpa using hd⟩

/-! ### Batch inversion -/

/-- `D 0 * ... * D (m - 1)`. -/
def Pd (D : ℕ → F) (m : ℕ) : F := ∏ i ∈ Finset.range m, D i

theorem Pd_succ (D : ℕ → F) (m : ℕ) : Pd D (m + 1) = Pd D m * D m := Finset.prod_range_succ _ _

theorem Pd_ne (D : ℕ → F) (m : ℕ) (h : ∀ i < m, D i ≠ 0) : Pd D m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => h i (Finset.mem_range.mp hi)

theorem prefix_products_v (D : ℕ → F) (v o : Array A9 78#usize) (n : Usize) (h1 : 1 ≤ n.val)
    (hn : n.val ≤ 78) (hv : Pre v D n.val) :
    ultrahonk_core.shplemini.prefix_products v o n ⦃ q =>
      Pre q (fun k => Pd D (k + 1)) n.val ⦄ := by
  unfold ultrahonk_core.shplemini.prefix_products
  step with rd_v v 0#usize _ (by simp) (hv 0 (by omega)) as ⟨f, hf⟩
  step with clone_v f _ hf as ⟨f1, hf1⟩
  rw [update_ok _ _ _ (by simp)]; simp only [bind_ok]
  unfold ultrahonk_core.shplemini.prefix_products_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => 1 ≤ x.2.val ∧ x.2.val ≤ n.val ∧ Pre x.1 (fun k => Pd D (k + 1)) x.2.val)
  · rintro ⟨q, i⟩ ⟨hi1, hin, hq⟩
    unfold ultrahonk_core.shplemini.prefix_products_loop.body
    dsimp only at hi1 hin hq ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step as ⟨i1, hi1'⟩
      step with rd_v q i1 _ (by scalar_tac) (hq i1.val (by scalar_tac)) as ⟨f0, hf0⟩
      step with rd_v v i _ (by scalar_tac) (hv i.val hlt) as ⟨g, hg⟩
      step with mul_ff_ss f0 g _ _ hf0 hg as ⟨f2, hf2⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [show i2.val = i.val + 1 by scalar_tac]
      refine hq.set i f2 rfl (by scalar_tac) (FV.of_eq hf2 ?_)
      rw [show i1.val + 1 = i.val by scalar_tac, Pd_succ]
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rwa [this] at hq
  · refine ⟨by simp, by simpa using h1, ?_⟩
    exact (Pre.zero _ (fun k => Pd D (k + 1))).set 0#usize f1 (by simp) (by simp)
      (by simpa [Pd] using hf1)

theorem sweep_v (D : ℕ → F) (v o : Array A9 78#usize) (n : Usize) (h1 : 1 ≤ n.val)
    (hn : n.val ≤ 78) (hv : Pre v D n.val) (ho : Pre o (fun k => Pd D (k + 1)) n.val)
    (hD : ∀ i < n.val, D i ≠ 0) (inv : A9) (hi : FV inv (Pd D n.val)⁻¹) :
    ultrahonk_core.shplemini.sweep v o n inv ⦃ q => Pre q (fun k => (D k)⁻¹) n.val ⦄ := by
  unfold ultrahonk_core.shplemini.sweep ultrahonk_core.shplemini.sweep_loop
  apply spec_bind (Pₘ := fun (x : Array A9 78#usize × A9) => FV x.2 (D 0)⁻¹ ∧
    ∀ k, 1 ≤ k → k < n.val → FV (x.1.val[k]!) (D k)⁻¹)
  · apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
      (inv := fun x => 1 ≤ x.2.2.val ∧ x.2.2.val ≤ n.val ∧ FV x.2.1 (Pd D x.2.2.val)⁻¹ ∧
        Pre x.1 (fun k => Pd D (k + 1)) x.2.2.val ∧
        ∀ k, x.2.2.val ≤ k → k < n.val → FV (x.1.val[k]!) (D k)⁻¹)
    · rintro ⟨q, c, i⟩ ⟨hi1, hin, hc, hq, hr⟩
      unfold ultrahonk_core.shplemini.sweep_loop.body
      dsimp only at hi1 hin hc hq hr ⊢
      split
      · have hlt : 1 < i.val := by scalar_tac
        step as ⟨i1, hi1'⟩
        step as ⟨i2, hi2⟩
        have e1 : i.val = i1.val + 1 := by omega
        have e2 : i1.val = i2.val + 1 := by omega
        clear hi1' hi2
        have hd : D i1.val ≠ 0 := hD _ (by omega)
        have hP : Pd D i1.val ≠ 0 := Pd_ne D _ fun j hj => hD j (by omega)
        step with rd_v q i2 _ (by scalar_tac) (hq i2.val (by omega)) as ⟨f0, hf0⟩
        step with mul_ff_ss c f0 _ _ hc hf0 as ⟨f1, hf1⟩
        rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
        step with rd_v v i1 _ (by scalar_tac) (hv i1.val (by omega)) as ⟨f2, hf2⟩
        step with mul_ff_os c f2 _ _ hc hf2 as ⟨c1, hc1⟩
        refine ⟨by omega, by omega, FV.of_eq hc1 ?_, ?_, ?_, by omega⟩
        · rw [e1, Pd_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hd, mul_one]
        · intro k hk
          rw [set_get (n := 78#usize) _ i1 _ _ (by scalar_tac), ite_eq_right (by omega)]
          exact hq k (by omega)
        · intro k hk hkn
          rw [set_get (n := 78#usize) _ i1 _ _ (by scalar_tac)]
          split
          · rename_i e
            refine FV.of_eq hf1 ?_
            rw [e, ← e2, e1, Pd_succ, mul_inv, mul_comm (Pd D i1.val)⁻¹, mul_assoc,
              inv_mul_cancel₀ hP, mul_one]
          · exact hr k (by omega) hkn
      · have : i.val = 1 := by scalar_tac
        simp only [spec_ok]
        rw [this] at hc hr
        exact ⟨by simpa [Pd] using hc, hr⟩
    · exact ⟨h1, le_refl _, hi, ho, fun k h h' => by dsimp only at h; omega⟩
  · rintro ⟨q, c⟩ ⟨hc, hr⟩
    dsimp only at hc hr
    show Array.update q 0#usize c ⦃ _ ⦄
    rw [update_ok _ _ _ (by simp)]
    simp only [spec_ok]
    intro k hk
    rw [set_get (n := 78#usize) _ 0#usize _ _ (by simp)]
    split
    · rename_i e
      have : k = 0 := by simpa using e
      subst this; exact hc
    · rename_i e
      exact hr k (by have : k ≠ 0 := by simpa using e
                     omega) hk

/-! ### The hint -/

/-- The bytes of the next inverse answer: zeros past the end. -/
def hintBytes (log : host_log.HostLog) : Array U8 32#usize :=
  log.answers.inverses.val.getD log.hints.val.length (Array.repeat 32#usize 0#u8)

/-- The next inverse answer, read modulo `r`. -/
def hint (log : host_log.HostLog) : F := (Consistency.Core.beNum (hintBytes log) : F)

/-- `log'` is `log` with the hint request `x` appended, and nothing else changed. -/
def Hinted (log : host_log.HostLog) (x : F) (log' : host_log.HostLog) : Prop :=
  log' = { log with hints := log'.hints } ∧ log'.hints.val = log.hints.val ++ [wordsOf x]

/-- The host instance of `HostLog`. -/
abbrev HI := host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64

theorem digest_at_v (a : Slice (Array U8 32#usize)) (i : Usize) :
    host_log.digest_at a i ⦃ d => d = a.val.getD i.val (Array.repeat 32#usize 0#u8) ⦄ := by
  unfold host_log.digest_at
  dsimp only
  split
  · rename_i h
    have h' : i.val < a.val.length := by simpa using h
    step as ⟨x, hx⟩
    rw [hx, List.getD_eq_getElem _ _ h']
  · rename_i h
    have h' : a.val.length ≤ i.val := by simpa using h
    simp only [spec_ok]
    rw [List.getD_eq_default _ _ h']

/-- The words of a nonzero scalar are not all zero. -/
theorem same_words_zero (X : F) (h0 : X ≠ 0) :
    host_log.same_words (wordsOf X) (Array.repeat 4#usize 0#u64) ⦃ b => b = false ⦄ := by
  have hx : X.val < 2 ^ 256 := (ZMod.val_lt X).trans Library.r_lt
  have hw : ∀ k, (w64 X.val k).val = X.val / 2 ^ (64 * k) % 2 ^ 64 := fun k => by unfold w64; rfl
  have hne : X.val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero X).mp e)
  have key : ¬ ((w64 X.val 0).val = 0 ∧ (w64 X.val 1).val = 0 ∧ (w64 X.val 2).val = 0 ∧
      (w64 X.val 3).val = 0) := by
    rw [hw, hw, hw, hw]
    norm_num at hx ⊢
    omega
  have e : ∀ i : Usize, ∀ hi : i.val < 4, Array.index_usize (wordsOf X) i = ok (w64 X.val i.val) := by
    intro i hi
    rw [index_ok' (wordsOf X) i (by simpa using hi)]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, k = i.val := ⟨_, rfl⟩
    rw [← hk] at hi ⊢
    interval_cases k <;> simp [wordsOf, Array.make]
  have z : ∀ i : Usize, i.val < 4 →
      Array.index_usize (Array.repeat 4#usize 0#u64) i = ok 0#u64 := by
    intro i hi
    rw [index_ok' _ i (by simpa using hi)]
    congr 1
    obtain ⟨k, hk⟩ : ∃ k, k = i.val := ⟨_, rfl⟩
    rw [← hk] at hi ⊢
    interval_cases k <;> simp [Array.repeat]
  unfold host_log.same_words
  rw [e _ (by simp), e _ (by simp), e _ (by simp), e _ (by simp), z _ (by simp), z _ (by simp),
    z _ (by simp), z _ (by simp)]
  simp only [bind_ok]
  have c : ∀ k, (w64 X.val k = 0#u64 ↔ (w64 X.val k).val = 0) := fun k =>
    ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [c]
  split
  · split
    · split
      · simp only [spec_ok, decide_eq_false_iff_not]
        intro h3
        exact key ⟨by assumption, by assumption, by assumption, h3⟩
      · simp
    · simp
  · simp

/-- The host's inverse of a nonzero `X`: it logs the request and returns the next answer. On zero
the real host traps, and `HostLog` panics. -/
theorem fr_inverse_v (log : host_log.HostLog) (hh : log.hints.val.length < Usize.max) (x : A9)
    (X : F) (hx : FV x X) (h0 : X ≠ 0) :
    HI.fr_inverse log x ⦃ y log' => FV y (hint log) ∧ Hinted log X log' ⦄ := by
  show host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.fr_inverse log x ⦃ _ ⦄
  unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.fr_inverse
    host_log.HostLog.inverse_words
  step with to_plain_v x X hx as ⟨p, hp⟩
  step with to_words_v p X hp as ⟨w, hw⟩
  subst hw
  step with same_words_zero X h0 as ⟨b, hb⟩
  subst hb
  simp only [massert, Bool.false_eq_true, not_false_eq_true, ite_true, bind_ok]
  step with digest_at_v _ _ as ⟨d, hd⟩
  step with alloc.vec.Vec.push_spec log.hints (wordsOf X) hh as ⟨v, hv⟩
  step with PublicInputs.from_array_v d as ⟨f, hf⟩
  have hdd : d = hintBytes log := by rw [hd]; simp [hintBytes]
  refine ⟨by rw [hint, ← hdd]; exact hf, rfl, by rw [hv]⟩

theorem checked_v (x h : A9) (X H : F) (hx : FV x X) (hh : FV h H) :
    ultrahonk_core.field.Fr.checked_inverse x h ⦃ o =>
      if X * H = 1 then o = some h else o = none ⦄ := by
  unfold ultrahonk_core.field.Fr.checked_inverse
  step with mul_ff_ss x h _ _ hx hh as ⟨f, hf⟩
  step with PublicInputs.fr_eq_v f _ _ _ hf one_v as ⟨b, hb⟩
  split
  · rename_i h1; simp only [spec_ok]; rw [ite_eq_left (hb.mp h1)]; trivial
  · rename_i h1; simp only [spec_ok]; rw [ite_eq_right fun e => h1 (hb.mpr e)]; trivial

/-- What the batch inversion of the denominators `D 0 .. D (N - 1)` does from `log`. -/
def InvPost (D : ℕ → F) (N : ℕ) (log : host_log.HostLog)
    (res : core.result.Result (Array A9 78#usize) ultrahonk_core.CheckError)
    (log' : host_log.HostLog) : Prop :=
  if ∃ i < N, D i = 0 then res = .Err .ShpleminiFailed ∧ log' = log
  else Hinted log (Pd D N) log' ∧
    if Pd D N * hint log = 1 then ∃ v, res = .Ok v ∧ Pre v (fun k => (D k)⁻¹) N
    else res = .Err .ShpleminiFailed

theorem InvPost.zero {D : ℕ → F} {N : ℕ} (log : host_log.HostLog) (h : ∃ i < N, D i = 0) :
    InvPost D N log (.Err .ShpleminiFailed) log := by
  unfold InvPost; rw [ite_eq_left h]; exact ⟨rfl, rfl⟩

theorem InvPost.good {D : ℕ → F} {N : ℕ} {log log' : host_log.HostLog} (h : ¬∃ i < N, D i = 0)
    (hl : Hinted log (Pd D N) log') (h1 : Pd D N * hint log = 1) {v : Array A9 78#usize}
    (hv : Pre v (fun k => (D k)⁻¹) N) : InvPost D N log (.Ok v) log' := by
  unfold InvPost; rw [ite_eq_right h, ite_eq_left h1]; exact ⟨hl, v, rfl, hv⟩

theorem InvPost.bad {D : ℕ → F} {N : ℕ} {log log' : host_log.HostLog} (h : ¬∃ i < N, D i = 0)
    (hl : Hinted log (Pd D N) log') (h1 : Pd D N * hint log ≠ 1) :
    InvPost D N log (.Err .ShpleminiFailed) log' := by
  unfold InvPost; rw [ite_eq_right h, ite_eq_right h1]; exact ⟨hl, rfl⟩

theorem batch_inverse_v (D : ℕ → F) (log : host_log.HostLog)
    (hh : log.hints.val.length < Usize.max) (v o : Array A9 78#usize) (n : Usize)
    (h1 : 1 ≤ n.val) (hn : n.val ≤ 78) (hv : Pre v D n.val) :
    ultrahonk_core.shplemini.batch_inverse HI log v o n ⦃ r log' q =>
      InvPost D n.val log (match r with | .Ok _ => .Ok q | .Err e => .Err e) log' ⦄ := by
  unfold ultrahonk_core.shplemini.batch_inverse
  step with prefix_products_v D v o n h1 hn hv as ⟨q, hq⟩
  step as ⟨i, hi⟩
  have hq' := hq i.val (by scalar_tac)
  dsimp only at hq'
  rw [show i.val + 1 = n.val by scalar_tac] at hq'
  step with rd_v q i _ (by scalar_tac) hq' as ⟨f, hf⟩
  step with clone_v f _ hf as ⟨x, hx⟩
  step with fzero_v x _ hx as ⟨b, hb⟩
  split
  · rename_i hb1
    have h0 := hb.mp hb1
    have : ∃ i < n.val, D i = 0 := by
      by_contra hc; push Not at hc; exact Pd_ne D _ hc h0
    simp only [spec_ok]
    exact InvPost.zero log this
  · rename_i hb1
    have h0 : Pd D n.val ≠ 0 := fun e => hb1 (hb.mpr e)
    have hne : ∀ i < n.val, D i ≠ 0 := fun i hi e =>
      h0 (Finset.prod_eq_zero (Finset.mem_range.mpr hi) e)
    have hnex : ¬∃ i < n.val, D i = 0 := by push Not; exact hne
    apply spec_bind (fr_inverse_v log hh x _ hx h0)
    rintro ⟨y, log1⟩ ⟨hy, hl⟩
    apply spec_bind (checked_v x y _ _ hx hy)
    intro c hc
    by_cases hp : Pd D n.val * hint log = 1
    · rw [ite_eq_left hp] at hc; subst hc
      have hyi : FV y (Pd D n.val)⁻¹ := FV.of_eq hy (eq_inv_of_mul_eq_one_right hp)
      apply spec_bind (sweep_v D v q n h1 hn hv hq hne y hyi)
      intro w hw
      simp only [spec_ok]
      exact InvPost.good hnex hl hp hw
    · rw [ite_eq_right hp] at hc; subst hc
      simp only [spec_ok]
      exact InvPost.bad hnex hl hp

theorem any_zero_v (D : ℕ → F) (x : Array A9 78#usize) (n : Usize) (hn : n.val ≤ 78)
    (hx : Pre x D n.val) (hD : ∀ i < n.val, D i ≠ 0) :
    ultrahonk_core.shplemini.any_zero x n ⦃ b => b = false ⦄ := by
  unfold ultrahonk_core.shplemini.any_zero ultrahonk_core.shplemini.any_zero_loop
  apply loop.spec_decr_nat (measure := fun i => n.val - i.val) (inv := fun i => i.val ≤ n.val)
  · intro i hi
    unfold ultrahonk_core.shplemini.any_zero_loop.body
    split
    · have hlt : i.val < n.val := by scalar_tac
      step with rd_v x i _ (by scalar_tac) (hx i.val hlt) as ⟨f, hf⟩
      step with fzero_v f _ hf as ⟨b, hb⟩
      split
      · rename_i h; exact absurd (hb.mp h) (hD _ hlt)
      · step as ⟨i1, hi1⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [spec_ok]
  · simp

theorem batchSize_le (s : Scalars) (hn : s.n ≤ 25) : batchSize s ≤ 78 := by
  unfold batchSize foldEnd; split <;> omega

theorem batchSize_pos (s : Scalars) : 1 ≤ batchSize s := by unfold batchSize foldEnd; omega

/-- `inverted_denominators` inverts the model's denominators with one checked hint. -/
theorem inverted_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (log : host_log.HostLog) (hh : log.hints.val.length < Usize.max) (q : Array A9 25#usize)
    (n : Usize) (hn : n.val ≤ 25) (h1 : 1 ≤ n.val) (hs : s.n = n.val) (hq : Pre q (sq s) n.val) :
    ultrahonk_core.shplemini.inverted_denominators HI log s.zk tp q n ⦃ r log' =>
      InvPost (den s) (batchSize s) log r log' ⦄ := by
  unfold ultrahonk_core.shplemini.inverted_denominators ultrahonk_core.field.Fr.zero_array
  step with Consistency.Core.generator_o as ⟨g, hg1, hg2⟩
  have hg : FV g Consistency.g := ⟨hg1, hg2⟩
  step as ⟨i, hi⟩
  step as ⟨fe, hfe⟩
  have hfe' : fe.val = foldEnd s := by unfold foldEnd; scalar_tac
  step with rd_v q 0#usize _ (by simp) (hq 0 (by omega)) as ⟨f, hf⟩
  have hf : FV f (sq s 0) := by simpa using hf
  step with sub_ss _ f _ _ hr.z hf as ⟨f1, hf1⟩
  rw [update_ok _ _ _ (by simp)]; simp only [bind_ok]
  step with add_ss _ f _ _ hr.z hf as ⟨f2, hf2⟩
  rw [update_ok _ _ _ (by simp)]; simp only [bind_ok]
  step with clone_v _ _ hr.R as ⟨f3, hf3⟩
  rw [update_ok _ _ _ (by simp)]; simp only [bind_ok]
  have h3 := ((((Pre.zero (Array.repeat 78#usize ultrahonk_core.field.Fr.ZERO) (den s)).set
    0#usize f1 (by simp) (by simp) (by simpa [den] using hf1)).set 1#usize f2 (by simp) (by simp)
    (by simpa [den] using hf2)).set 2#usize f3 (by simp) (by simp) (by simpa [den] using hf3))
  step with folds_v s _ q _ n hn hs h3 hq hr.u as ⟨d4, hd4⟩
  step with pairs_v s d4 _ q n hn h1 hs hr.z hd4 hq as ⟨d5, hd5⟩
  apply spec_bind (Pₘ := fun (x : Array A9 78#usize × Usize) =>
    x.2.val = batchSize s ∧ Pre x.1 (den s) (batchSize s))
  · split
    · rename_i hz
      step with mul_ff_ss g _ _ _ hg hr.R as ⟨f4, hf4⟩
      step with sub_ss _ f4 _ _ hr.z hf4 as ⟨f5, hf5⟩
      have hfl : foldEnd s ≤ 76 := by unfold foldEnd; omega
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step with sub_ss _ _ _ _ hr.z one_v as ⟨f6, hf6⟩
      step as ⟨i1, hi1⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨bs, hbs⟩
      have e : batchSize s = foldEnd s + 1 + 1 := by unfold batchSize; rw [ite_eq_left hz]
      refine ⟨by omega, ?_⟩
      rw [e]
      refine (hd5.set fe f5 hfe' (by scalar_tac) ?_).set i1 f6 (by scalar_tac) (by scalar_tac) ?_
      · rw [den_fe s (by omega)]; exact hf5
      · rw [den_fe1 s (by omega)]; exact hf6
    · rename_i hz
      have e : batchSize s = foldEnd s := by unfold batchSize; rw [ite_eq_right hz]; rfl
      simp only [spec_ok]
      rw [e]; exact ⟨hfe', hd5⟩
  rintro ⟨d6, bs⟩ ⟨hbs, hd6⟩
  dsimp only at hbs hd6 ⊢
  have hB := batchSize_le s (by omega)
  have hB1 := batchSize_pos s
  apply spec_bind (batch_inverse_v (den s) log hh d6 _ bs (by omega) (by omega)
    (by rw [hbs]; exact hd6))
  rintro ⟨r, log', w⟩ hp
  rw [hbs] at hp
  rcases r with ⟨⟩ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch]
    unfold InvPost at hp
    split at hp
    · exact absurd hp.1 (by simp)
    · rename_i hz
      push Not at hz
      obtain ⟨hl, hp⟩ := hp
      split at hp
      · rename_i hone
        obtain ⟨w', hw, hp⟩ := hp
        cases hw
        step with any_zero_v _ w bs (by omega) (by rw [hbs]; exact hp)
          (fun i hi => inv_ne_zero (hz i (by omega))) as ⟨b, hb⟩
        subst hb
        simp only [Bool.false_eq_true, ite_false, spec_ok]
        exact InvPost.good (by push Not; exact hz) hl hone hp
      · exact absurd hp (by simp)
  · apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) e)
    rintro _ rfl
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok]
    apply spec_bind (Pₘ := fun x => x = core.result.Result.Err e) ((spec_ok _).mpr rfl)
    rintro _ rfl
    exact (spec_ok _).mpr hp

end Shplemini.Core
