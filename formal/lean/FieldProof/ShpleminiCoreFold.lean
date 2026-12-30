import FieldProof.ShpleminiCoreEntity
/-! The fold rounds and the Libra terms of `ultrahonk_core::shplemini`: MSM slots
`unshifted + 1 .. B` and the constant term. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

theorem fold_pos_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp) (b : A9)
    (hb : FV b (batched s)) (q fp : Array A9 25#usize) (v : Array A9 78#usize) (n : Usize)
    (hn : n.val ≤ 25) (hs : s.n = n.val) (hq : Pre q (sq s) n.val)
    (hfp : Pre fp (foldProduct s) n.val) (hv : Pre v (di s) (3 + n.val)) :
    ultrahonk_core.shplemini.compute_fold_pos_evaluations tp.sumcheck_u_challenges b
      pf.gemini_a_evaluations q fp v n ⦃ o => Pre o (acc s) n.val ⦄ := by
  unfold ultrahonk_core.shplemini.compute_fold_pos_evaluations
    ultrahonk_core.field.Fr.zero_array
    ultrahonk_core.shplemini.compute_fold_pos_evaluations_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (measure := fun x => x.2.2.val)
    (inv := fun x => x.2.2.val ≤ n.val ∧ FV x.1 (acc s x.2.2.val) ∧
      ∀ k, x.2.2.val ≤ k → k < n.val → FV (x.2.1.val[k]!) (acc s k))
  · rintro ⟨c, o, i⟩ ⟨hi, hc, ho⟩
    unfold ultrahonk_core.shplemini.compute_fold_pos_evaluations_loop.body
    dsimp only at hi hc ho ⊢
    split
    · have hlt : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have e1 : i.val = i1.val + 1 := by scalar_tac
      clear hi1
      step with rd_v q i1 _ (by scalar_tac) (hq i1.val (by omega)) as ⟨w, hw⟩
      step with add_lazy_v w w _ _ hw hw as ⟨w2, hw2⟩
      step with rd_v _ i1 _ (by scalar_tac) (hr.a i1.val (by omega)) as ⟨g, hg⟩
      step with rd_v _ i1 _ (by scalar_tac) (hr.u i1.val (by omega)) as ⟨u, hu⟩
      step with rd_v fp i1 _ (by scalar_tac) (hfp i1.val (by omega)) as ⟨f2, hf2⟩
      step with sub_lazy_v u f2 _ _ hu hf2 as ⟨f3, hf3⟩
      step with fma_sd_v c w2 g f3 _ _ _ _ hc hw2 hg hf3 as ⟨rd, hrd⟩
      step as ⟨i2, hi2⟩
      step with rd_v v i2 _ (by scalar_tac) (hv i2.val (by omega)) as ⟨f4, hf4⟩
      step with mul_ff_os rd f4 _ _ hrd hf4 as ⟨c1, hc1⟩
      step with clone_v c1 _ hc1 as ⟨f5, hf5⟩
      have ea : (acc s i.val * (sq s i1.val + sq s i1.val) +
          s.a i1.val * (s.u i1.val - foldProduct s i1.val)) * di s i2.val = acc s i1.val := by
        rw [acc_lt s i1.val (by omega), e1, hi2, foldProduct]; ring
      rw [ea] at hc1 hf5
      rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok, spec_ok]
      refine ⟨by omega, hc1, fun k hk hkn => ?_, by omega⟩
      rw [set_get (n := 25#usize) _ i1 _ _ (by scalar_tac)]
      split
      · rename_i e; rw [e]; exact hf5
      · exact ho k (by omega) hkn
    · have : i.val = 0 := by scalar_tac
      simp only [spec_ok]
      intro k hk; exact ho k (by omega) hk
  · refine ⟨le_refl _, ?_, fun k h h' => by dsimp only at h; omega⟩
    dsimp only
    rw [acc_ge s n.val (by omega)]; exact hb

/-- Writing slot `m` extends the filled slots. -/
theorem Filled.set {s : Scalars} {p : Points} {c : Claim} {m : ℕ} (h : Filled s p c m)
    (i j : Usize) (x : A9) (q : Point) (hi : i.val = m) (hj : j.val = m) (hm : m < 67)
    (hx : PV x (scalar s m)) (hq : q = point s p m) (l : Usize) :
    Filled s p { commitments := c.commitments.set j q, scalars := c.scalars.set i x, len := l }
      (m + 1) := by
  intro k hk
  dsimp only
  rw [set_get (n := 67#usize) _ i _ _ (by simp; omega),
    set_get (n := 67#usize) _ j _ _ (by simp; omega), hi, hj]
  by_cases e : k = m
  · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]; exact ⟨hx, hq⟩
  · rw [ite_eq_right e, ite_eq_right e]; exact h k (by omega)

/-- The constant term after `m` fold rounds. -/
noncomputable def ctF (s : Scalars) (m : ℕ) : F :=
  ct0 s + ∑ i ∈ Finset.range m, (sfNeg s i * s.a (i + 1) + sfPos s i * acc s (i + 1))

theorem fold_terms_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (c : Claim) (v : Array A9 78#usize) (o : Array A9 25#usize) (x : A9) (n un : Usize)
    (hn : n.val ≤ 25) (h1 : 1 ≤ n.val) (hs : s.n = n.val) (hun : un.val = U s)
    (hc : Filled s p c (U s + 1)) (hv : Pre v (di s) (foldEnd s)) (ho : Pre o (acc s) n.val)
    (hx : PV x (ct0 s)) :
    ultrahonk_core.shplemini.fold_terms CI c pf tp v o x n un ⦃ r c' =>
      PV r.1 (ctFold s) ∧ PV r.2 (s.nu ^ (2 * s.n)) ∧ Filled s p c' (U s + s.n) ∧
        c'.len = c.len ⦄ := by
  unfold ultrahonk_core.shplemini.fold_terms
  have hU : U s ≤ 37 := by have := mask_le s; unfold U; omega
  have hfe : foldEnd s = 3 * n.val + 1 := by unfold foldEnd; omega
  step with square_v _ _ hr.nu as ⟨n2, hn2⟩
  step with to_plain_v n2 _ hn2 as ⟨bc, hbc⟩
  apply spec_bind (Pₘ := fun (y : Claim × A9 × A9) => Filled s p y.1 (U s + s.n) ∧
    PV y.2.1 (ctFold s) ∧ PV y.2.2 (s.nu ^ (2 * s.n)) ∧ y.1.len = c.len)
  · unfold ultrahonk_core.shplemini.fold_terms_loop
    apply loop.spec_decr_nat (measure := fun y => n.val - y.2.2.2.val)
      (inv := fun y => y.2.2.2.val + 1 ≤ n.val ∧ Filled s p y.1 (U s + 1 + y.2.2.2.val) ∧
        PV y.2.1 (ctF s y.2.2.2.val) ∧ PV y.2.2.1 (s.nu ^ (2 * y.2.2.2.val + 2)) ∧
        y.1.len = c.len)
    · rintro ⟨c, a, b, i⟩ ⟨hi, hc, ha, hb, hl⟩
      unfold ultrahonk_core.shplemini.fold_terms_loop.body
      dsimp only at hi hc ha hb hl ⊢
      step as ⟨i1, hi1⟩
      split
      · have hlt : i.val + 1 < n.val := by scalar_tac
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        step with rd_v v i4 _ (by scalar_tac) (hv i4.val (by omega)) as ⟨f1, hf1⟩
        step with pmul_s b f1 _ _ hb hf1 as ⟨sp, hsp⟩
        step with pmul_s b _ _ _ hb hr.nu as ⟨pp, hpp⟩
        step as ⟨i5, hi5⟩
        step as ⟨i6, hi6⟩
        step with rd_v v i6 _ (by scalar_tac) (hv i6.val (by omega)) as ⟨f2, hf2⟩
        step with pmul_o pp f2 _ _ hpp hf2 as ⟨sn, hsn⟩
        have hsp : PV sp (sfPos s i.val) := PV.of_eq hsp (by
          rw [sfPos, show i4.val = 3 + s.n + 2 * i.val by omega])
        have hsn : PV sn (sfNeg s i.val) := PV.of_eq hsn (by
          rw [sfNeg, show i6.val = 3 + s.n + 2 * i.val + 1 by omega])
        step with pneg_v sn _ hsn as ⟨p1, hp1⟩
        step with psub_o p1 sp _ _ hp1 hsp as ⟨p2, hp2⟩
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
        have hai := hr.a (i.val + 1) (by omega)
        have hoi := ho (i.val + 1) (by omega)
        rw [show i.val + 1 = i1.val by omega] at hai hoi
        step with rd_v _ i1 _ (by scalar_tac) hai as ⟨f3, hf3⟩
        step with rd_v o i1 _ (by scalar_tac) hoi as ⟨f4, hf4⟩
        step with pma_v sn f3 sp f4 _ _ _ _ hsn hf3 hsp hf4 as ⟨ac, hac⟩
        step with padd_o a ac _ _ ha hac as ⟨a1, ha1⟩
        step with pmul_o b n2 _ _ hb hn2 as ⟨b1, hb1⟩
        step as ⟨i9, hi9⟩
        rw [index_ok' _ i (by scalar_tac)]; simp only [bind_ok]
        rw [put_ok _ _ _ (by omega)]; simp only [bind_ok, spec_ok]
        refine ⟨by omega, ?_, PV.of_eq ha1 ?_, PV.of_eq hb1 ?_, hl, by omega⟩
        · rw [show U s + 1 + i1.val = U s + 1 + i.val + 1 by omega]
          refine hc.set i8 i9 p2 _ (by omega) (by omega) (by omega) ?_ ?_ _
          · rw [scalar_fold s i.val (by omega)]
            exact PV.of_eq hp2 (by unfold foldScalar; ring)
          · rw [point_fold s p i.val (by omega)]; exact hr.fold i.val (by omega)
        · unfold ctF
          rw [show i1.val = i.val + 1 by omega, Finset.sum_range_succ]; ring
        · rw [show 2 * i1.val + 2 = 2 * i.val + 2 + 2 by omega, pow_add _ _ 2]; ring
      · have hin : i.val + 1 = n.val := by scalar_tac
        simp only [spec_ok]
        refine ⟨?_, ?_, ?_, hl⟩
        · rwa [show U s + 1 + i.val = U s + s.n by omega] at hc
        · refine PV.of_eq ha ?_
          rw [ctF, ctFold, show s.n - 1 = i.val by omega]
        · rwa [show 2 * i.val + 2 = 2 * s.n by omega] at hb
    · refine ⟨by simpa using h1, by simpa using hc, ?_, ?_, rfl⟩
      · exact PV.of_eq hx (by simp [ctF])
      · exact PV.of_eq hbc (by simp [pow_two])
  · rintro ⟨c', a, b⟩ ⟨hc', ha, hb, hl⟩
    exact (spec_ok _).mpr ⟨ha, hb, hc', hl⟩

theorem libra_v (s : Scalars) (p : Points) (pf) (vk) (tp) (hr : Rep s p pf vk tp)
    (z) (hz : pf.zk = some z) (c : Claim) (v : Array A9 78#usize) (x b : A9) (bd fe : Usize)
    (hn : s.n ≤ 25) (h1 : 1 ≤ s.n) (hbd : bd.val = U s + s.n) (hfe : fe.val = foldEnd s)
    (hc : Filled s p c (U s + s.n)) (hv : Pre v (di s) (batchSize s))
    (hx : PV x (ctFold s)) (hb : PV b (s.nu ^ (2 * s.n))) :
    ultrahonk_core.shplemini.libra_terms CI c z tp v x b bd fe ⦃ r c' =>
      PV r (ctZk s) ∧ Filled s p c' (B s) ∧ c'.len = c.len ⦄ := by
  unfold ultrahonk_core.shplemini.libra_terms
  have hzk : s.zk = true := by rw [hr.zk, hz]; rfl
  obtain ⟨-, -, hL, -, hE⟩ := hr.zkp z hz
  have hU : U s = 37 := by unfold U mask; rw [ite_eq_left hzk]
  have hbs : batchSize s = foldEnd s + 2 := by unfold batchSize; rw [ite_eq_left hzk]
  have hf76 : foldEnd s ≤ 76 := by unfold foldEnd; omega
  step with rd_v v 0#usize _ (by simp) (hv 0 (by omega)) as ⟨d0, hd0⟩
  have hd0 : FV d0 (di s 0) := by simpa using hd0
  step with pmul_s b d0 _ _ hb hd0 as ⟨s0, hs0⟩
  step with pmul_s b _ _ _ hb hr.nu as ⟨c0, hc0⟩
  step with rd_v _ 0#usize _ (by simp) (hE 0 (by omega)) as ⟨e0, he0⟩
  step with pmul_s s0 e0 _ _ hs0 he0 as ⟨t0, ht0⟩
  step with padd_s x t0 _ _ hx ht0 as ⟨a0, ha0⟩
  step with rd_v v fe _ (by scalar_tac) (hv fe.val (by omega)) as ⟨d1, hd1⟩
  step with pmul_s c0 d1 _ _ hc0 hd1 as ⟨s1, hs1⟩
  step with pmul_s c0 _ _ _ hc0 hr.nu as ⟨c1, hc1⟩
  step with rd_v _ 1#usize _ (by simp) (hE 1 (by omega)) as ⟨e1, he1⟩
  step with pmul_s s1 e1 _ _ hs1 he1 as ⟨t1, ht1⟩
  step with padd_s a0 t1 _ _ ha0 ht1 as ⟨a1, ha1⟩
  step with pmul_s c1 d0 _ _ hc1 hd0 as ⟨s2, hs2⟩
  step with pmul_s c1 _ _ _ hc1 hr.nu as ⟨c2, hc2⟩
  step with rd_v _ 2#usize _ (by simp) (hE 2 (by omega)) as ⟨e2, he2⟩
  step with pmul_s s2 e2 _ _ hs2 he2 as ⟨t2, ht2⟩
  step with padd_s a1 t2 _ _ ha1 ht2 as ⟨a2, ha2⟩
  step as ⟨i, hi⟩
  step with rd_v v i _ (by scalar_tac) (hv i.val (by omega)) as ⟨d3, hd3⟩
  step with pmul_s c2 d3 _ _ hc2 hd3 as ⟨s3, hs3⟩
  step with pmul_s c2 _ _ _ hc2 hr.nu as ⟨c3, hc3⟩
  step with pmul_s c3 d0 _ _ hc3 hd0 as ⟨s4, hs4⟩
  step with rd_v _ 3#usize _ (by simp) (hE 3 (by omega)) as ⟨e3, he3⟩
  step with pmul_s s4 e3 _ _ hs4 he3 as ⟨t3, ht3⟩
  step with padd_s a2 t3 _ _ ha2 ht3 as ⟨a3, ha3⟩
  have hs0 : PV s0 (sfLibra s 0) := PV.of_eq hs0 (by simp [sfLibra, libraDen]; ring)
  have hs1 : PV s1 (sfLibra s 1) := PV.of_eq hs1 (by
    rw [hfe]; simp only [sfLibra, libraDen]; simp; ring)
  have hs2 : PV s2 (sfLibra s 2) := PV.of_eq hs2 (by simp [sfLibra, libraDen]; ring)
  have hs3 : PV s3 (sfLibra s 3) := PV.of_eq hs3 (by
    rw [hi, hfe]; simp only [sfLibra, libraDen]; simp; ring)
  have hs4 : PV s4 (sfLibra s 4) := PV.of_eq hs4 (by simp [sfLibra, libraDen]; ring)
  step with pneg_v s0 _ hs0 as ⟨p4, hp4⟩
  rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
  step with pneg_v s1 _ hs1 as ⟨p5, hp5⟩
  step with pneg_v s2 _ hs2 as ⟨p6, hp6⟩
  step with padd_s p5 p6 _ _ hp5 hp6 as ⟨p7, hp7⟩
  step with pneg_v s3 _ hs3 as ⟨p8, hp8⟩
  step with padd_o p7 p8 _ _ hp7 hp8 as ⟨p9, hp9⟩
  step as ⟨i1, hi1⟩
  rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
  step with pneg_v s4 _ hs4 as ⟨p10, hp10⟩
  step as ⟨i2, hi2⟩
  rw [update_ok _ _ _ (by scalar_tac)]; simp only [bind_ok]
  rw [index_ok' _ 0#usize (by simp)]; simp only [bind_ok]
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  rw [index_ok' _ 1#usize (by simp)]; simp only [bind_ok]
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  rw [index_ok' _ 2#usize (by simp)]; simp only [bind_ok]
  rw [put_ok _ _ _ (by omega)]; simp only [bind_ok]
  refine (spec_ok _).mpr ⟨PV.of_eq ha3 ?_, ?_, rfl⟩
  · unfold ctZk
    rw [hfe]; simp only [sfLibra, libraDen]; simp; ring
  · rw [B_true s hzk]
    have l0 : z.libra_commitments.val[(0#usize).val]! = point s p (U s + s.n) := by
      have := point_libra s p hzk h1 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this]; exact hL 0 (by omega)
    have l1 : z.libra_commitments.val[(1#usize).val]! = point s p (U s + s.n + 1) := by
      rw [point_libra s p hzk h1 1 (by omega)]; exact hL 1 (by omega)
    have l2 : z.libra_commitments.val[(2#usize).val]! = point s p (U s + s.n + 2) := by
      rw [point_libra s p hzk h1 2 (by omega)]; exact hL 2 (by omega)
    have g0 : PV p4 (scalar s (U s + s.n)) := by rw [scalar_lib0 s hzk h1]; exact hp4
    have g1 : PV p9 (scalar s (U s + s.n + 1)) := by rw [scalar_lib1 s hzk h1]; exact hp9
    have g2 : PV p10 (scalar s (U s + s.n + 2)) := by rw [scalar_lib2 s hzk h1]; exact hp10
    have hM : U s + s.n + 2 < 67 := by omega
    generalize U s + s.n = M at *
    have f0 := hc.set bd bd p4 _ hbd hbd (by omega) g0 l0 c.len
    have f1 := f0.set i1 i1 p9 _ (by omega) (by omega) (by omega) g1 l1 c.len
    exact f1.set i2 i2 p10 _ (by omega) (by omega) (by omega) g2 l2 c.len

end Shplemini.Core
