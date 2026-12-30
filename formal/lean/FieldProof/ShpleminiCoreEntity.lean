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

theorem evaluations_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (m : Usize) (hm : m.val = mask s) :
    ultrahonk_core.shplemini.batched_evaluations pf m ⦃ o => Pre o (E s) (U s + 5) ⦄ := by
  unfold ultrahonk_core.shplemini.batched_evaluations ultrahonk_core.field.Fr.zero_array
  have hm1 := mask_le s
  simp only [bind_ok]
  apply spec_bind (Pₘ := fun (o : Array A9 42#usize) => Pre o (E s) (mask s))
  · rcases mask_eq s p pf vk tp hr with ⟨h, h0, -⟩ | ⟨x, h, h1, hz⟩
    · rw [h, h0]; simp only [spec_ok]; exact Pre.zero _ _
    · rw [h, h1]; dsimp only
      step with clone_v _ _ (hr.zkp x h).2.1 as ⟨f, hf⟩
      rw [update_ok _ _ _ (by simp)]; simp only [spec_ok]
      refine (Pre.zero _ (E s)).set 0#usize f (by simp) (by simp) ?_
      have : E s 0 = s.me := by simp [E, U, ue, hz]
      rw [this]; exact hf
  intro o ho
  unfold ultrahonk_core.shplemini.batched_evaluations_loop
  apply loop.spec_decr_nat (measure := fun x => 41 - x.2.val)
    (inv := fun x => x.2.val ≤ 41 ∧ Pre x.1 (E s) (mask s + x.2.val))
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
      refine ho.set i2 f1 (by omega) (by scalar_tac) ?_
      rw [E_shift s _ (by omega), Nat.add_sub_cancel_left]; exact hf1
    · rename_i hge
      have : i.val = 41 := by simp at hge; omega
      simp only [spec_ok]
      rw [this] at ho
      exact ho.mono (by unfold U; omega)
  · exact ⟨by simp, by simpa using ho⟩

theorem rho_powers_v (R : F) (g : A9) (hg : FV g R) (n : Usize) (hn : n.val ≤ 42) :
    ultrahonk_core.shplemini.rho_powers g n ⦃ o => Pre o (fun k => R ^ k) n.val ⦄ := by
  unfold ultrahonk_core.shplemini.rho_powers ultrahonk_core.field.Fr.zero_array
    ultrahonk_core.shplemini.rho_powers_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ n.val ∧ Pre x.1 (fun k => R ^ k) x.2.2.val ∧
      FV x.2.1 (R ^ x.2.2.val))
  · rintro ⟨o, c, i⟩ ⟨hi, ho, hc⟩
    unfold ultrahonk_core.shplemini.rho_powers_loop.body
    dsimp only at hi ho hc ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step with clone_v c _ hc as ⟨f, hf⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step with mul_ff_os c g _ _ hc hg as ⟨c1, hc1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [hi1]; exact ho.set i f rfl (by scalar_tac) hf
      · rw [hi1, pow_succ]; exact hc1
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rwa [this] at ho
  · exact ⟨by simp, Pre.zero _ _, by simpa using one_v⟩

/-- Reading an entry of a `Plain` array. -/
theorem rdp_v {N : Usize} (d : Array A9 N) (i : Usize) (x : F) (h : i.val < N.val)
    (hx : PV (d.val[i.val]!) x) : Array.index_usize d i ⦃ y => PV y x ⦄ := by
  rw [index_ok' d i h]; exact (spec_ok _).mpr hx

theorem unshifted_v (c : Array A9 67#usize) (g : A9) (G R : F) (hg : PV g G)
    (w : Array A9 42#usize) (n : Usize) (hn : n.val ≤ 42) (hw : Pre w (fun k => R ^ k) n.val) :
    ultrahonk_core.shplemini.unshifted_scalars c g w n ⦃ o =>
      (∀ k < n.val, PV (o.val[1 + k]!) (G * R ^ k)) ∧ o.val[0]! = c.val[0]! ⦄ := by
  unfold ultrahonk_core.shplemini.unshifted_scalars
    ultrahonk_core.shplemini.unshifted_scalars_loop
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.val)
    (inv := fun x => x.2.val ≤ n.val ∧ (∀ k < x.2.val, PV (x.1.val[1 + k]!) (G * R ^ k)) ∧
      x.1.val[0]! = c.val[0]!)
  · rintro ⟨o, i⟩ ⟨hi, ho, h0⟩
    unfold ultrahonk_core.shplemini.unshifted_scalars_loop.body
    dsimp only at hi ho h0 ⊢
    split
    · have hlt : i.val < n.val := by scalar_tac
      step with rd_v w i _ (by scalar_tac) (hw i.val hlt) as ⟨f, hf⟩
      step with pmul_s g f _ _ hg hf as ⟨y, hy⟩
      step as ⟨i1, hi1⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      refine ⟨by omega, fun k hk => ?_, ?_, by omega⟩
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac)]
        split
        · have : k = i.val := by omega
          subst this; exact hy
        · exact ho k (by omega)
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac), ite_eq_right (by omega)]; exact h0
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at ho; exact ⟨ho, h0⟩
  · exact ⟨by simp, fun k hk => by simp at hk, rfl⟩

theorem shifted_v (c : Array A9 67#usize) (g : A9) (G R : F) (hg : PV g G)
    (w : Array A9 42#usize) (st un : Usize) (hst : st.val + 5 ≤ 67) (hun : un.val + 5 ≤ 42)
    (hw : Pre w (fun k => R ^ k) (un.val + 5)) (X : ℕ → F)
    (hc : ∀ k < 5, PV (c.val[st.val + k]!) (X k)) :
    ultrahonk_core.shplemini.shifted_scalars c g w st un ⦃ o =>
      (∀ k < 5, PV (o.val[st.val + k]!) (X k + G * R ^ (un.val + k))) ∧
        ∀ k, ¬(st.val ≤ k ∧ k < st.val + 5) → o.val[k]! = c.val[k]! ⦄ := by
  unfold ultrahonk_core.shplemini.shifted_scalars
    ultrahonk_core.shplemini.shifted_scalars_loop
  apply loop.spec_decr_nat (measure := fun x => 5 - x.2.val)
    (inv := fun x => x.2.val ≤ 5 ∧
      (∀ k < x.2.val, PV (x.1.val[st.val + k]!) (X k + G * R ^ (un.val + k))) ∧
      ∀ k, ¬(st.val ≤ k ∧ k < st.val + x.2.val) → x.1.val[k]! = c.val[k]!)
  · rintro ⟨o, i⟩ ⟨hi, ho, h0⟩
    unfold ultrahonk_core.shplemini.shifted_scalars_loop.body
    simp only [ultrahonk_core.types.NUMBER_TO_BE_SHIFTED]
    dsimp only at hi ho h0 ⊢
    split
    · have hlt : i.val < 5 := by scalar_tac
      step as ⟨i1, hi1⟩
      step with rdp_v o i1 (X i.val) (by scalar_tac)
        (by rw [h0 _ (by omega), hi1]; exact hc _ hlt) as ⟨y, hy⟩
      step as ⟨i2, hi2⟩
      step with rd_v w i2 _ (by scalar_tac) (hw i2.val (by omega)) as ⟨f, hf⟩
      step with pmul_s g f _ _ hg hf as ⟨y1, hy1⟩
      step with padd_s y y1 _ _ hy hy1 as ⟨y2, hy2⟩
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i3, hi3⟩
      refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, by omega⟩
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac)]
        split
        · have : k = i.val := by omega
          subst this; rw [hi2] at hy2; exact hy2
        · exact ho k (by omega)
      · rw [set_get (n := 67#usize) _ i1 _ _ (by scalar_tac), ite_eq_right (by omega)]; exact h0 k (by omega)
    · have : i.val = 5 := by scalar_tac
      simp only [spec_ok]
      rw [this] at ho h0; exact ⟨ho, h0⟩
  · exact ⟨by simp, fun k hk => by simp at hk, fun k _ => rfl⟩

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
  simp only [ultrahonk_core.types.NUMBER_TO_BE_SHIFTED]
  step as ⟨ba, hba⟩
  step with evaluations_v s p pf vk tp hr m hm as ⟨ev, hev⟩
  step with rho_powers_v _ _ hr.rho ba (by omega) as ⟨w, hw⟩
  have hbU : ba.val = U s + 5 := by omega
  step with prefix_v ev ba (by simp; omega) as ⟨x, hxl, _, hx⟩
  step with prefix_v w ba (by simp; omega) as ⟨y, hyl, _, hy⟩
  step with dots_v x y (E s) (fun k => s.rho ^ k) (by omega) (by omega)
    (fun k hk => by rw [hx k (by omega)]; exact hev k (by omega))
    (fun k hk => by rw [hy k (by omega)]; exact hw k (by omega)) as ⟨b, hb⟩
  rw [hxl, hbU, batched_eq] at hb
  step with fneg_v us' _ hus as ⟨f3, hf3⟩
  step with to_plain_v f3 _ hf3 as ⟨un', hun'⟩
  step with fneg_v ss' _ hss as ⟨f4, hf4⟩
  step with to_plain_v f4 _ hf4 as ⟨sn, hsn⟩
  have hun' : PV un' (-us s) := hun'
  have hsn : PV sn (-ss s) := hsn
  step with unshifted_v _ un' _ s.rho hun' w un (by omega) (hw.mono (by omega)) as ⟨c2, hc2, hc20⟩
  step as ⟨i, hi⟩
  step with index_v _ as ⟨i1, hi1, _⟩
  have hi1 : i1.val = 28 := hi1
  step as ⟨i2, hi2⟩
  have hS : i2.val = S s := by unfold S; omega
  have hS' : S s = 29 + mask s := by unfold S; omega
  step with shifted_v c2 sn _ s.rho hsn w i2 un (by omega) (by omega) (hw.mono (by omega))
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
      rw [hS, hun] at this
      rw [Nat.add_sub_cancel_left]; exact this
    · rename_i h
      rw [hc30 k (by omega)]
      have := hc2 (k - 1) (by omega)
      rwa [show 1 + (k - 1) = k by omega] at this

end Shplemini.Core
