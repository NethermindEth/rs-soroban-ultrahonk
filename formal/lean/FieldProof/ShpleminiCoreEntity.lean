import FieldProof.ShpleminiCoreInv
/-! The entity terms of `ultrahonk_core::shplemini`: MSM slots `0 .. unshifted` and the
batched evaluation. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- The MSM terms under construction. -/
abbrev Claim := ultrahonk_core.shplemini.BatchOpeningClaim host_log.Bytes64

/-- The first `m` slots hold the model's terms. -/
def Filled (s : Scalars) (p : Points) (c : Claim) (m : ℕ) : Prop :=
  ∀ i < m, PV (c.scalars.val[i]!) (scalar s i) ∧ c.commitments.val[i]! = point s p i

/-- `E k`: evaluation `k` in batching order, the shifted ones last. -/
def E (s : Scalars) (k : ℕ) : F := if k < U s then ue s k else s.e (36 + (k - U s))

theorem batched_eq (s : Scalars) :
    ∑ k ∈ Finset.range (U s + 5), E s k * s.rho ^ k = batched s := by
  unfold batched
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [E, ite_eq_left (Finset.mem_range.mp hk)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [E, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- `E` past the masking slot reads the sumcheck evaluations in order. -/
theorem E_shift (s : Scalars) (k : ℕ) (hk : mask s ≤ k) : E s k = s.e (k - mask s) := by
  unfold E ue U mask at *
  cases hz : s.zk <;> simp only [hz, ite_true, ite_false, Bool.false_eq_true] at hk ⊢
  · split
    · rfl
    · congr 1; omega
  · split
    · rw [ite_eq_right (by omega)]
    · congr 1; omega

theorem mask_eq (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp) :
    (pf.zk = none ∧ mask s = 0 ∧ s.zk = false) ∨
      ∃ x, pf.zk = some x ∧ mask s = 1 ∧ s.zk = true := by
  have h := hr.zk
  unfold mask
  cases hz : pf.zk with
  | none => left; rw [hz] at h; simp at h; simp [h]
  | some x => right; rw [hz] at h; simp at h; exact ⟨x, rfl, by simp [h], h⟩

/-- `D k` below `m`, and `0` from `m` on. -/
def cut (D : ℕ → F) (m k : ℕ) : F := if k < m then D k else 0

theorem cut_zero (D : ℕ → F) :
    Pre (Array.repeat 42#usize ultrahonk_core.field.Fr.ZERO) (cut D 0) 42 := by
  intro k hk
  simp only [Array.repeat, Array.from_val]
  rw [cut, ite_eq_right (by omega), getElem!_pos _ k (by simpa using hk), List.getElem_replicate]
  exact zero_v

/-- Writing entry `m` moves the cut past it. -/
theorem cut_set {d : Array A9 42#usize} {D : ℕ → F} {m : ℕ} (h : Pre d (cut D m) 42) (i : Usize)
    (x : A9) (hi : i.val = m) (hN : m < 42) (hx : FV x (D m)) :
    Pre (d.set i x) (cut D (m + 1)) 42 := by
  intro k hk
  rw [set_get d i x k (by scalar_tac)]
  split
  · rename_i e
    rw [e, hi, cut, ite_eq_left (by omega)]; exact hx
  · have := h k hk
    unfold cut at this ⊢
    by_cases e : k < m
    · rw [ite_eq_left (by omega)]; rwa [ite_eq_left e] at this
    · rw [ite_eq_right (by omega)]; rwa [ite_eq_right e] at this

/-- The sum over all 42 entries is the batched evaluation. -/
theorem cut_batched (s : Scalars) :
    ∑ k ∈ Finset.range 42, cut (E s) (U s + 5) k * s.rho ^ k = batched s := by
  have hm1 := mask_le s
  rw [← batched_eq, show 42 = U s + 5 + (1 - mask s) by unfold U; omega, Finset.sum_range_add,
    Finset.sum_eq_zero (s := Finset.range (1 - mask s)) fun k _ => by
      rw [cut, ite_eq_right (by omega), zero_mul], add_zero]
  exact Finset.sum_congr rfl fun k hk => by rw [cut, ite_eq_left (Finset.mem_range.mp hk)]

theorem evaluations_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (m : Usize) (hm : m.val = mask s) :
    ultrahonk_core.shplemini.batched_evaluations pf m ⦃ o =>
      Pre o (cut (E s) (U s + 5)) 42 ⦄ := by
  unfold ultrahonk_core.shplemini.batched_evaluations ultrahonk_core.field.Fr.zero_array
  have hm1 := mask_le s
  simp only [bind_ok]
  apply spec_bind (Pₘ := fun (o : Array A9 42#usize) => Pre o (cut (E s) (mask s)) 42)
  · rcases mask_eq s p pf vk tp hr with ⟨h, h0, -⟩ | ⟨x, h, h1, hz⟩
    · rw [h, h0]; simp only [spec_ok]; exact cut_zero _
    · rw [h, h1]; dsimp only
      step with clone_v _ _ (hr.zkp x h).2.1 as ⟨f, hf⟩
      rw [update_ok _ _ _ (by simp)]; simp only [spec_ok]
      refine cut_set (cut_zero (E s)) 0#usize f (by simp) (by simp) ?_
      have : E s 0 = s.me := by simp [E, U, ue, hz]
      rw [this]; exact hf
  intro o ho
  unfold ultrahonk_core.shplemini.batched_evaluations_loop
  apply loop.spec_decr_nat (measure := fun x => 41 - x.2.val)
    (inv := fun x => x.2.val ≤ 41 ∧ Pre x.1 (cut (E s) (mask s + x.2.val)) 42)
  · rintro ⟨o, i⟩ ⟨hi, ho⟩
    unfold ultrahonk_core.shplemini.batched_evaluations_loop.body
    dsimp only at hi ho ⊢
    simp only [lift, bind_ok]
    split
    · rename_i hlt
      have hlt : i.val < 41 := by simpa using hlt
      step with rd_v _ i _ (by scalar_tac) (hr.e i.val hlt) as ⟨f, hf⟩
      step with clone_v f _ hf as ⟨f1, hf1⟩
      step as ⟨i2, hi2⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hi3, ← Nat.add_assoc]
      refine cut_set ho i2 f1 (by omega) (by omega) ?_
      rw [E_shift s _ (by omega), Nat.add_sub_cancel_left]; exact hf1
    · rename_i hge
      have : i.val = 41 := by simp at hge; omega
      simp only [spec_ok]
      rwa [this, show mask s + 41 = U s + 5 by unfold U; omega] at ho
  · exact ⟨by simp, by simpa using ho⟩

theorem rho_powers_v (R : F) (g : A9) (hg : FV g R) :
    ultrahonk_core.shplemini.rho_powers g ⦃ o => Pre o (fun k => R ^ k) 7 ⦄ := by
  unfold ultrahonk_core.shplemini.rho_powers
  step with square_v g _ hg as ⟨p2, h2⟩
  step with mul_ff_ss p2 g _ _ h2 hg as ⟨p3, h3⟩
  step with square_v p2 _ h2 as ⟨p4, h4⟩
  step with mul_ff_ss p2 p3 _ _ h2 h3 as ⟨p5, h5⟩
  step with square_v p3 _ h3 as ⟨p6, h6⟩
  step with clone_v g _ hg as ⟨p1, h1⟩
  intro k hk
  interval_cases k
  · exact FV.of_eq one_v (by ring)
  · exact FV.of_eq h1 (by ring)
  · exact FV.of_eq h2 (by ring)
  · exact FV.of_eq h3 (by ring)
  · exact FV.of_eq h4 (by ring)
  · exact FV.of_eq h5 (by ring)
  · exact FV.of_eq h6 (by ring)

/-- One Horner step: six terms join the sum of the terms above them. -/
theorem horner_step (D : ℕ → F) (R : F) (a n : ℕ) :
    (∑ k ∈ Finset.range n, D (a + 6 + k) * R ^ k) * R ^ 6 +
      ∑ k ∈ Finset.range 6, D (a + k) * R ^ k =
    ∑ k ∈ Finset.range (6 + n), D (a + k) * R ^ k := by
  rw [Finset.sum_range_add, add_comm, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_add, ← Nat.add_assoc]; ring

theorem batch_evaluations_v (D : ℕ → F) (R : F) (ev : Array A9 42#usize) (hev : Pre ev D 42)
    (w : Array A9 7#usize) (hw : Pre w (fun k => R ^ k) 7) :
    ultrahonk_core.shplemini.batch_evaluations ev w ⦃ b =>
      FV b (∑ k ∈ Finset.range 42, D k * R ^ k) ⦄ := by
  unfold ultrahonk_core.shplemini.batch_evaluations
  apply spec_bind (Pₘ := fun (g : Usize) => g.val = 7)
  · simp only [ultrahonk_core.shplemini.RHO_GROUPS, ultrahonk_core.shplemini.MAX_BATCHED,
      ultrahonk_core.shplemini.RHO_GROUP, ultrahonk_core.types.NUMBER_UNSHIFTED_ZK,
      ultrahonk_core.types.NUMBER_UNSHIFTED, ultrahonk_core.types.NUM_MASKING_POLYNOMIALS,
      ultrahonk_core.types.NUMBER_TO_BE_SHIFTED]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨g, hg⟩
    simp at hi hj; omega
  intro g hg
  unfold ultrahonk_core.shplemini.batch_evaluations_loop
  apply loop.spec_decr_nat (measure := fun x => x.2.val)
    (inv := fun x => x.2.val ≤ 7 ∧
      FV x.1 (∑ k ∈ Finset.range (42 - 6 * x.2.val), D (6 * x.2.val + k) * R ^ k))
  · rintro ⟨c, i⟩ ⟨hi, hc⟩
    unfold ultrahonk_core.shplemini.batch_evaluations_loop.body
    simp only [ultrahonk_core.shplemini.RHO_GROUP, Array.index_SliceIndexRangeUsizeSlice,
      Array.index_SliceIndexRangeToUsizeSlice]
    dsimp only at hi hc ⊢
    split
    · have hpos : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨st, hst⟩
      step as ⟨en, hen⟩
      step with range_v ev st en (by omega) (by scalar_tac) as ⟨x, hxl, hx⟩
      step with prefix_v w 6#usize (by simp) as ⟨y, hyl, _, hy⟩
      have hxl : x.val.length = 6 := by omega
      have hyl : y.val.length = 6 := by simpa using hyl
      step with dots_v x y (fun k => D (st.val + k)) (fun k => R ^ k) (by omega) (by omega)
        (fun k hk => by rw [hx k (by omega)]; exact hev _ (by omega))
        (fun k hk => by rw [hy k (by omega)]; exact hw k (by omega)) as ⟨t, ht⟩
      step with rd_v w 6#usize _ (by simp) (hw 6 (by omega)) as ⟨f, hf⟩
      step with mul_ff_os c f _ _ hc hf as ⟨c1, hc1⟩
      step with add_os c1 t _ _ hc1 ht as ⟨c2, hc2⟩
      refine ⟨by omega, FV.of_eq hc2 ?_, by omega⟩
      rw [hxl, show 6 * i.val = st.val + 6 by omega, horner_step,
        show 6 + (42 - (st.val + 6)) = 42 - 6 * i1.val by omega, show st.val = 6 * i1.val by omega]
    · have h0 : i.val = 0 := by scalar_tac
      simp only [spec_ok]
      simpa [h0] using hc
  · refine ⟨by dsimp only; omega, ?_⟩
    dsimp only
    rw [hg]; simpa using zero_v

theorem rho_unshifted_v (s : Scalars) (g : A9) (hg : FV g s.rho) (w : Array A9 7#usize)
    (hw : Pre w (fun k => s.rho ^ k) 7) :
    ultrahonk_core.shplemini.rho_unshifted g w s.zk ⦃ c => FV c (s.rho ^ U s) ⦄ := by
  unfold ultrahonk_core.shplemini.rho_unshifted
  simp only [ultrahonk_core.shplemini.RHO_GROUP]
  step with rd_v w 6#usize _ (by simp) (hw 6 (by omega)) as ⟨p6, h6⟩
  step with square_v p6 _ h6 as ⟨p12, h12⟩
  step with mul_ff_ss p12 p6 _ _ h12 h6 as ⟨p18, h18⟩
  step with square_v p18 _ h18 as ⟨p36, h36⟩
  unfold U mask
  split
  · step with mul_ff_os p36 g _ _ h36 hg as ⟨p37, h37⟩
    exact FV.of_eq h37 (by simp; ring)
  · simp only [spec_ok]
    exact FV.of_eq h36 (by simp; ring)

/-- Reading an entry of a `Plain` array. -/
theorem rdp_v {N : Usize} (d : Array A9 N) (i : Usize) (x : F) (h : i.val < N.val)
    (hx : PV (d.val[i.val]!) x) : Array.index_usize d i ⦃ y => PV y x ⦄ := by
  rw [index_ok' d i h]; exact (spec_ok _).mpr hx

theorem unshifted_v (c : Array A9 67#usize) (g r : A9) (G R : F) (hg : PV g G) (hr : FV r R)
    (n : Usize) (hn : n.val ≤ 42) :
    ultrahonk_core.shplemini.unshifted_scalars c g r n ⦃ o =>
      (∀ k < n.val, PV (o.val[1 + k]!) (G * R ^ k)) ∧ o.val[0]! = c.val[0]! ⦄ := by
  unfold ultrahonk_core.shplemini.unshifted_scalars
    ultrahonk_core.shplemini.unshifted_scalars_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ n.val ∧ (∀ k < x.2.2.val, PV (x.1.val[1 + k]!) (G * R ^ k)) ∧
      x.1.val[0]! = c.val[0]! ∧ PV x.2.1 (G * R ^ x.2.2.val))
  · rintro ⟨o, y, i⟩ ⟨hi, ho, h0, hy⟩
    unfold ultrahonk_core.shplemini.unshifted_scalars_loop.body
    dsimp only at hi ho h0 hy ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step with pclone_v y as ⟨f, hf⟩
      subst hf
      step as ⟨i1, hi1⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step with pmul_o _ r _ _ hy hr as ⟨y1, hy1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, fun k hk => ?_, ?_, ?_, by omega⟩
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac)]
        split
        · have : k = i.val := by omega
          subst this; exact hy
        · exact ho k (by omega)
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac), ite_eq_right (by omega)]; exact h0
      · rw [hi2, pow_succ, ← mul_assoc]; exact hy1
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at ho; exact ⟨ho, h0⟩
  · exact ⟨by simp, fun k hk => by simp at hk, rfl, by simpa using hg⟩

theorem shifted_v (c : Array A9 67#usize) (g r : A9) (G R : F) (hg : PV g G) (hr : FV r R)
    (st : Usize) (hst : st.val + 5 ≤ 67) (X : ℕ → F)
    (hc : ∀ k < 5, PV (c.val[st.val + k]!) (X k)) :
    ultrahonk_core.shplemini.shifted_scalars c g r st ⦃ o =>
      (∀ k < 5, PV (o.val[st.val + k]!) (X k + G * R ^ k)) ∧
        ∀ k, ¬(st.val ≤ k ∧ k < st.val + 5) → o.val[k]! = c.val[k]! ⦄ := by
  unfold ultrahonk_core.shplemini.shifted_scalars
    ultrahonk_core.shplemini.shifted_scalars_loop
  apply loop.spec_decr_nat (measure := fun x => 5 - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ 5 ∧
      (∀ k < x.2.2.val, PV (x.1.val[st.val + k]!) (X k + G * R ^ k)) ∧
      (∀ k, ¬(st.val ≤ k ∧ k < st.val + x.2.2.val) → x.1.val[k]! = c.val[k]!) ∧
      PV x.2.1 (G * R ^ x.2.2.val))
  · rintro ⟨o, y1, i⟩ ⟨hi, ho, h0, hy1⟩
    unfold ultrahonk_core.shplemini.shifted_scalars_loop.body
    simp only [ultrahonk_core.types.NUMBER_TO_BE_SHIFTED]
    dsimp only at hi ho h0 hy1 ⊢
    split
    · have hlt : i.val < 5 := by scalar_tac
      step as ⟨i1, hi1⟩
      step with rdp_v o i1 (X i.val) (by scalar_tac)
        (by rw [h0 _ (by omega), hi1]; exact hc _ hlt) as ⟨y, hy⟩
      step with padd_s y y1 _ _ hy hy1 as ⟨y2, hy2⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step with pmul_o y1 r _ _ hy1 hr as ⟨y3, hy3⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, ?_, by omega⟩
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac)]
        split
        · have : k = i.val := by omega
          subst this; exact hy2
        · exact ho k (by omega)
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac), ite_eq_right (by omega)]; exact h0 k (by omega)
      · rw [hi3, pow_succ, ← mul_assoc]; exact hy3
    · have : i.val = 5 := by scalar_tac
      simp only [spec_ok]
      rw [this] at ho h0; exact ⟨ho, h0⟩
  · exact ⟨by simp, fun k hk => by simp at hk, fun k _ => rfl, by simpa using hg⟩

theorem keys_v (c : Array Point 67#usize) (vk : Array Point 28#usize) (st : Usize)
    (hst : st.val + 28 ≤ 67) :
    ultrahonk_core.shplemini.key_commitments CI c vk st ⦃ o =>
      (∀ k < 28, o.val[st.val + k]! = vk.val[k]!) ∧
        ∀ k, ¬(st.val ≤ k ∧ k < st.val + 28) → o.val[k]! = c.val[k]! ⦄ := by
  unfold ultrahonk_core.shplemini.key_commitments ultrahonk_core.shplemini.key_commitments_loop
  apply loop.spec_decr_nat (measure := fun x => 28 - x.2.val)
    (inv := fun x => x.2.val ≤ 28 ∧ (∀ k < x.2.val, x.1.val[st.val + k]! = vk.val[k]!) ∧
      ∀ k, ¬(st.val ≤ k ∧ k < st.val + x.2.val) → x.1.val[k]! = c.val[k]!)
  · rintro ⟨o, i⟩ ⟨hi, ho, h0⟩
    unfold ultrahonk_core.shplemini.key_commitments_loop.body
    simp only [ultrahonk_core.types.NUMBER_OF_PRECOMPUTED_ENTITIES]
    dsimp only at hi ho h0 ⊢
    split
    · have hlt : i.val < 28 := by scalar_tac
      step as ⟨i1, hi1⟩
      rw [index_ok' vk i (by scalar_tac)]; simp only [bind_ok]
      rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, by omega⟩
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac)]
        split
        · have : k = i.val := by omega
          subst this; rfl
        · exact ho k (by omega)
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac), ite_eq_right (by omega)]; exact h0 k (by omega)
    · have : i.val = 28 := by scalar_tac
      simp only [spec_ok]
      rw [this] at ho h0; exact ⟨ho, h0⟩
  · exact ⟨by simp, fun k hk => by simp at hk, fun k _ => rfl⟩

theorem commitments_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (c : Array Point 67#usize) (m : Usize) (hm : m.val = mask s) :
    ultrahonk_core.shplemini.entity_commitments CI c pf vk m ⦃ o =>
      (∀ i, 1 ≤ i → i ≤ U s → o.val[i]! = point s p i) ∧ o.val[0]! = c.val[0]! ⦄ := by
  unfold ultrahonk_core.shplemini.entity_commitments
  have hm1 := mask_le s
  apply spec_bind (Pₘ := fun (o : Array Point 67#usize) =>
    (s.zk = true → o.val[1]! = p.mask) ∧ o.val[0]! = c.val[0]!)
  · rcases mask_eq s p pf vk tp hr with ⟨h, -, hz⟩ | ⟨x, h, -, hz⟩
    · rw [h]; simp only [spec_ok]; exact ⟨fun e => absurd (hz.symm.trans e) (by decide), trivial⟩
    · rw [h]; dsimp only
      rw [put_ok _ _ _ (by simp)]; simp only [spec_ok]
      refine ⟨fun _ => ?_, ?_⟩
      · rw [set_get (n := 67#usize) _ 1#usize _ _ (by simp), ite_eq_left (by simp)]; exact (hr.zkp x h).1
      · rw [set_get (n := 67#usize) _ 1#usize _ _ (by simp), ite_eq_right (by simp)]
  rintro o1 ⟨ho1, ho0⟩
  step as ⟨i, hi⟩
  step with keys_v o1 vk i (by omega) as ⟨o2, hk, hk0⟩
  step with index_v _ as ⟨i1, hi1, _⟩
  have hi1 : i1.val = 28 := hi1
  step as ⟨w, hw⟩
  have hwS : w.val = S s := by unfold S; omega
  have hS : S s = 29 + mask s := by unfold S; omega
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i2, hi2⟩
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i3, hi3⟩
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i4, hi4⟩
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i5, hi5⟩
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i6, hi6⟩
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i7, hi7⟩
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  step as ⟨i8, hi8⟩
  rw [put_ok _ _ _ (by omega)]; simp only [spec_ok]
  have b : ∀ x : Usize, x.val ≤ 60 → x.val < (67#usize).val := fun x h => by simp; omega
  have key : ∀ k, (((((((((o2.set w pf.w1).set i2 pf.w2).set i3 pf.w3).set i4 pf.w4).set i5
      pf.z_perm).set i6 pf.lookup_inverses).set i7 pf.lookup_read_counts).set i8
      pf.lookup_read_tags).val[k]! : Point) =
      if k = w.val + 7 then pf.lookup_read_tags else if k = w.val + 6 then pf.lookup_read_counts
      else if k = w.val + 5 then pf.lookup_inverses else if k = w.val + 4 then pf.z_perm
      else if k = w.val + 3 then pf.w4 else if k = w.val + 2 then pf.w3
      else if k = w.val + 1 then pf.w2 else if k = w.val then pf.w1 else o2.val[k]! := by
    intro k
    rw [set_get _ i8 _ _ (b _ (by omega)), set_get _ i7 _ _ (b _ (by omega)),
      set_get _ i6 _ _ (b _ (by omega)), set_get _ i5 _ _ (b _ (by omega)),
      set_get _ i4 _ _ (b _ (by omega)), set_get _ i3 _ _ (b _ (by omega)),
      set_get _ i2 _ _ (b _ (by omega)), set_get _ w _ _ (b _ (by omega)),
      hi2, hi3, hi4, hi5, hi6, hi7, hi8]
  refine ⟨fun k h1 hU => ?_, ?_⟩
  · refine (key k).trans ?_
    by_cases hkS : S s ≤ k
    · obtain ⟨j, rfl⟩ : ∃ j, k = S s + j := ⟨k - S s, by omega⟩
      have hj : j < 8 := by unfold U at hU; omega
      rw [point_wit s p j hj, hwS]
      interval_cases j <;> simp [hr.w0, hr.w1, hr.w2, hr.w3, hr.w4, hr.w5, hr.w6, hr.w7]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hv : 1 + mask s ≤ k
      · obtain ⟨j, rfl⟩ : ∃ j, k = 1 + mask s + j := ⟨k - (1 + mask s), by omega⟩
        have hj : j < 28 := by omega
        have := hk j hj
        rw [show i.val = 1 + mask s by omega] at this
        rw [this, point_vk s p j hj, hr.vk j hj]
      · have hk1 : k = 1 := by omega
        have hz : s.zk = true := by
          by_contra e
          have : mask s = 0 := by unfold mask; rw [ite_eq_right e]
          omega
        subst hk1
        rw [hk0 1 (by omega), point_mask s p hz]; exact ho1 hz
  · refine (key 0).trans ?_
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      hk0 0 (by omega)]
    exact ho0

theorem number_unshifted_v (s : Scalars) :
    ultrahonk_core.types.number_unshifted s.zk ⦃ n => n.val = U s ⦄ := by
  unfold ultrahonk_core.types.number_unshifted ultrahonk_core.types.NUMBER_UNSHIFTED_ZK
  simp only [ultrahonk_core.types.NUMBER_UNSHIFTED, ultrahonk_core.types.NUM_MASKING_POLYNOMIALS]
  unfold U mask
  split
  · step as ⟨n, hn⟩; exact hn
  · simp only [spec_ok]; rfl

theorem entity_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp) (c : Claim)
    (v : Array A9 78#usize) (hv : Pre v (di s) 3) :
    ultrahonk_core.shplemini.entity_terms CI c pf vk tp v ⦃ b c' =>
      FV b (batched s) ∧ Filled s p c' (U s + 1) ∧ c'.len = c.len ⦄ := by
  unfold ultrahonk_core.shplemini.entity_terms
  have hm1 := mask_le s
  have hU : U s = 36 + mask s := rfl
  have hzk : core.option.Option.is_some pf.zk = s.zk := by rw [hr.zk]; rfl
  dsimp only
  rw [hzk]
  apply spec_bind (Pₘ := fun (m : Usize) => m.val = mask s)
  · simp only [ultrahonk_core.types.NUM_MASKING_POLYNOMIALS]
    unfold mask; split <;> simp
  intro m hm
  step with number_unshifted_v s as ⟨un, hun⟩
  step with rd_v v 0#usize _ (by simp) (hv 0 (by omega)) as ⟨d0, hd0⟩
  step with rd_v v 1#usize _ (by simp) (hv 1 (by omega)) as ⟨d1, hd1⟩
  have hd0 : FV d0 (di s 0) := by simpa using hd0
  have hd1 : FV d1 (di s 1) := by simpa using hd1
  step with mul_ff_ss _ d1 _ _ hr.nu hd1 as ⟨f, hf⟩
  step with add_ss d0 f _ _ hd0 hf as ⟨us', hus⟩
  step with rd_v v 2#usize _ (by simp) (hv 2 (by omega)) as ⟨d2, hd2⟩
  have hd2 : FV d2 (di s 2) := by simpa using hd2
  step with sub_ss d0 f _ _ hd0 hf as ⟨f2, hf2⟩
  step with mul_ff_ss d2 f2 _ _ hd2 hf2 as ⟨ss', hss⟩
  step with pone_v as ⟨o, ho⟩
  rw [update_ok _ _ _ (by simp)]; simp only [bind_ok]
  rw [put_ok _ _ _ (by simp)]; simp only [bind_ok]
  step with evaluations_v s p pf vk tp hr m hm as ⟨ev, hev⟩
  step with rho_powers_v _ _ hr.rho as ⟨w, hw⟩
  step with batch_evaluations_v _ _ ev hev w hw as ⟨b, hb⟩
  rw [cut_batched] at hb
  step with fneg_v us' _ hus as ⟨f3, hf3⟩
  step with to_plain_v f3 _ hf3 as ⟨un', hun'⟩
  step with fneg_v ss' _ hss as ⟨f4, hf4⟩
  step with rho_unshifted_v s _ hr.rho w hw as ⟨f5, hf5⟩
  step with mul_ff_os f4 f5 _ _ hf4 hf5 as ⟨f6, hf6⟩
  step with to_plain_v f6 _ hf6 as ⟨sn, hsn⟩
  have hun' : PV un' (-us s) := hun'
  have hsn : PV sn (-ss s * s.rho ^ U s) := hsn
  step with unshifted_v _ un' _ _ s.rho hun' hr.rho un (by omega) as ⟨c2, hc2, hc20⟩
  step as ⟨i, hi⟩
  step with index_v _ as ⟨i1, hi1, _⟩
  have hi1 : i1.val = 28 := hi1
  step as ⟨i2, hi2⟩
  have hS : i2.val = S s := by unfold S; omega
  have hS' : S s = 29 + mask s := by unfold S; omega
  step with shifted_v c2 sn _ _ s.rho hsn hr.rho i2 (by omega)
    (fun k => -us s * s.rho ^ (S s + k - 1))
    (fun k hk => by
      have := hc2 (S s + k - 1) (by omega)
      rwa [show 1 + (S s + k - 1) = i2.val + k by omega] at this) as ⟨c3, hc3, hc30⟩
  step with commitments_v s p pf vk tp hr _ m hm as ⟨q, hq, hq0⟩
  refine ⟨hb, fun k hk => ?_⟩
  dsimp only
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨?_, ?_⟩
    · rw [hc30 0 (by omega), hc20, set_get (n := 67#usize) _ 0#usize _ _ (by simp), ite_eq_left (by simp), scalar_zero]
      exact ho
    · rw [hq0, set_get (n := 67#usize) _ 0#usize _ _ (by simp), ite_eq_left (by simp), point_zero, hr.q]
  · refine ⟨?_, hq k (by omega) (by omega)⟩
    rw [scalar_low s k (by omega) (by omega)]
    split
    · rename_i h
      obtain ⟨j, rfl⟩ : ∃ j, k = S s + j := ⟨k - S s, by omega⟩
      have := hc3 j (by omega)
      rw [hS] at this
      rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc]; exact this
    · rename_i h
      rw [hc30 k (by omega)]
      have := hc2 (k - 1) (by omega)
      rwa [show 1 + (k - 1) = k by omega] at this

end Shplemini.Core
