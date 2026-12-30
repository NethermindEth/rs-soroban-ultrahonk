import FieldProof.ConsistencyCoreOps
/-! `challenge_sum` of `ultrahonk_core::consistency`: the fraction `(Dp * Sp, Dp)`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency.Core

open Sumcheck (F fv pv Rm)
open Sumcheck.Round

/-- The product of `d_1 .. d_m`. -/
def Dq (x : F) (m : ℕ) : F := ∏ s ∈ Finset.range m, den x (s + 1)

/-- The sum of `lam_(s+1) / d_(s+1)` over `s < m`. -/
def Sq (x : F) (u : ℕ → F) (n m : ℕ) : F :=
  ∑ s ∈ Finset.range m, lam u n (s + 1) * (den x (s + 1))⁻¹

/-- One step of the fraction: `N / D + c / d_(m+1)` over `D d_(m+1)`. -/
theorem frac_step (x : F) (hx : x ^ 256 - 1 ≠ 0) (u : ℕ → F) (n m : ℕ) (N D c : F)
    (hD : D = Dq x m) (hN : N = D * Sq x u n m) (hc : c = lam u n (m + 1)) :
    N * den x (m + 1) + c * D = Dq x (m + 1) * Sq x u n (m + 1) ∧
      D * den x (m + 1) = Dq x (m + 1) := by
  have hd := den_ne x hx (m + 1)
  have hdd : den x (m + 1) * (den x (m + 1))⁻¹ = 1 := mul_inv_cancel₀ hd
  unfold Dq Sq at *
  rw [Finset.prod_range_succ, Finset.sum_range_succ, ← hD, ← hc, hN]
  refine ⟨?_, rfl⟩
  linear_combination (-(c * D)) * hdd

/-- The product of three denominators `d_i d_(i+1) d_(i+2)`, from `y = g^-i x`. -/
def blockDen (y : F) : F :=
  y * y * (y * gi ^ 3 - (gi + gi ^ 2 + gi ^ 3)) + y * (1 + gi + gi ^ 2) - 1

/-- The numerator of `1 / d_i + v / d_(i+1) + v^2 / d_(i+2)` over `blockDen y`. -/
def blockNum (v y : F) : F :=
  y * y * (v * gi ^ 2 + v * v * gi + gi ^ 3)
    + y * (v * -(1 + gi ^ 2) + v * v * -(1 + gi) + -(gi + gi ^ 2)) + (1 + v + v * v)

/-- One block of the fraction equals three steps: the terms `j`, `j + 1` and `j + 2` of round
`k`. -/
theorem block_step (x : F) (hx : x ^ 256 - 1 ≠ 0) (u : ℕ → F) (n k j : ℕ) (hk : k < n)
    (hj : j + 2 < 9) (N D : F) (hD : D = Dq x (9 * k + j)) (hN : N = D * Sq x u n (9 * k + j)) :
    N * blockDen (gi ^ (9 * k + j + 1) * x)
        + u k ^ j * D * blockNum (u k) (gi ^ (9 * k + j + 1) * x)
      = Dq x (9 * k + j + 3) * Sq x u n (9 * k + j + 3) ∧
      D * blockDen (gi ^ (9 * k + j + 1) * x) = Dq x (9 * k + j + 3) := by
  obtain ⟨n1, d1⟩ := frac_step x hx u n (9 * k + j) N D (u k ^ j) hD hN
    (lam_step u hk (by omega)).symm
  obtain ⟨n2, d2⟩ := frac_step x hx u n (9 * k + j + 1) _ _ (u k ^ (j + 1)) d1
    (n1.trans (by rw [d1])) (lam_step u hk (by omega)).symm
  obtain ⟨n3, d3⟩ := frac_step x hx u n (9 * k + j + 2) _ _ (u k ^ (j + 2)) d2
    (n2.trans (by rw [d2])) (lam_step u hk (by omega)).symm
  rw [← n3, ← d3]
  unfold blockDen blockNum den
  constructor <;> ring

/-- `BlockNumerator::new` returns the coefficients of `blockNum v` for `u = v`, `u2 = v^2`. -/
theorem numerator_o (u u2 : A9) (hu : Valid u) (hu2 : Valid u2) (h2 : fv u2 = fv u * fv u) :
    ultrahonk_core.consistency.BlockNumerator.new u u2 ⦃ p => Valid p.a ∧ Valid p.b ∧ Valid p.c ∧
      ∀ y, y * y * fv p.a + y * fv p.b + fv p.c = blockNum (fv u) y ⦄ := by
  unfold ultrahonk_core.consistency.BlockNumerator.new
  obtain ⟨h1, e1⟩ := one_spec
  step with q2_o as ⟨f, hf, ef⟩
  step with q_o as ⟨f1, hf1, ef1⟩
  step with mul_add_ff u f u2 f1 hu hf hu2 hf1 as ⟨f2, hf2, ef2⟩
  step with q3_o as ⟨f3, hf3, ef3⟩
  step with add_o f2 f3 hf2 hf3 as ⟨f4, hf4, ef4⟩
  step with b1_o as ⟨f5, hf5, ef5⟩
  step with b2_o as ⟨f6, hf6, ef6⟩
  step with mul_add_ff u f5 u2 f6 hu hf5 hu2 hf6 as ⟨f7, hf7, ef7⟩
  step with b0_o as ⟨f8, hf8, ef8⟩
  step with add_o f7 f8 hf7 hf8 as ⟨f9, hf9, ef9⟩
  step with add_o _ u h1 hu as ⟨f10, hf10, ef10⟩
  step with add_o f10 u2 hf10 hu2 as ⟨f11, hf11, ef11⟩
  refine ⟨hf4, hf9, hf11, fun y => ?_⟩
  rw [ef4, ef2, ef, ef1, ef3, ef9, ef7, ef5, ef6, ef8, ef11, ef10, e1, h2, blockNum]

/-- `BLOCKS` is `3`. -/
theorem blocks_o : ultrahonk_core.consistency.BLOCKS ⦃ c => c.val = 3 ⦄ := by
  unfold ultrahonk_core.consistency.BLOCKS ultrahonk_core.consistency.BLOCK
    ultrahonk_core.types.LIBRA_UNIVARIATES_LENGTH
  step as ⟨c, hc⟩
  simp [hc]

/-- The next weighted denominator: `u_k^(3b) * den` for `b = 1` and `b = 2`. -/
theorem weight_o {α : Type} (dn u3 w : A9) (hdn : Valid dn) (hu3 : Valid u3) (hw : Valid w) (v : F)
    (h3 : fv u3 = v ^ 3) (b i : Usize) (hb : 0 < b.val) (hi : i.val = 3) (f : A9 → α)
    (post : α → Prop)
    (h : ∀ w1, Valid w1 → (b.val < 3 → fv w1 = v ^ (3 * b.val) * fv dn) → post (f w1)) :
    (if b < i then
      if b = 1#usize then do
        let w1 ← Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul dn u3
        ok (f w1)
      else do
        let f3 ← ultrahonk_core.field.Fr.square u3
        let w1 ← Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul dn f3
        ok (f w1)
    else ok (f w)) ⦃ s => post s ⦄ := by
  split
  · rename_i hbi
    have hb3 : b.val < 3 := by scalar_tac
    split
    · rename_i hb1
      step with mul_ff dn u3 hdn hu3 as ⟨w1, hw1, ew1⟩
      apply h w1 hw1
      intro _
      have : b.val = 1 := by simp [hb1]
      rw [ew1, h3, this]; ring
    · rename_i hb1
      step with sqr_f u3 hu3 as ⟨f3, hf3, ef3⟩
      step with mul_ff dn f3 hdn hf3 as ⟨w1, hw1, ew1⟩
      apply h w1 hw1
      intro _
      have : b.val = 2 := by scalar_tac
      rw [ew1, ef3, h3, this]; ring
  · rename_i hbi
    have hb3 : ¬ b.val < 3 := by scalar_tac
    simp only [spec_ok]
    exact h w hw fun hlt => absurd hlt hb3

/-- The inner loop adds round `k`: indices `9k + 1 .. 9k + 9`. -/
theorem inner_o (one u3 : A9) (p : ultrahonk_core.consistency.BlockNumerator) (ho : Valid one)
    (ho' : fv one = 1) (hu3 : Valid u3) (hpa : Valid p.a) (hpb : Valid p.b) (hpc : Valid p.c)
    (X : F) (hX : X ^ 256 - 1 ≠ 0) (U : ℕ → F) (n k : ℕ) (hk : k < n) (hU3 : fv u3 = U k ^ 3)
    (hp : ∀ y, y * y * fv p.a + y * fv p.b + fv p.c = blockNum (U k) y)
    (x nm dn w : A9) (hx : Valid x) (hnm : Valid nm) (hdn : Valid dn) (hw : w = dn)
    (hx' : fv x = gi ^ (9 * k + 1) * X) (hdn' : fv dn = Dq X (9 * k))
    (hnm' : fv nm = Dq X (9 * k) * Sq X U n (9 * k)) :
    ultrahonk_core.consistency.challenge_sum_loop0_loop0 x nm dn one u3 p w 0#usize
      ⦃ x1 nm1 dn1 =>
        Valid x1 ∧ Valid nm1 ∧ Valid dn1 ∧ fv x1 = gi ^ (9 * k + 9 + 1) * X ∧
        fv dn1 = Dq X (9 * k + 9) ∧ fv nm1 = Dq X (9 * k + 9) * Sq X U n (9 * k + 9) ⦄ := by
  unfold ultrahonk_core.consistency.challenge_sum_loop0_loop0
  apply loop.spec_decr_nat (measure := fun s => 3 - s.2.2.2.2.val)
    (inv := fun s => s.2.2.2.2.val ≤ 3 ∧ Valid s.1 ∧ Valid s.2.1 ∧ Valid s.2.2.1 ∧
      Valid s.2.2.2.1 ∧ fv s.1 = gi ^ (9 * k + 3 * s.2.2.2.2.val + 1) * X ∧
      fv s.2.2.1 = Dq X (9 * k + 3 * s.2.2.2.2.val) ∧
      fv s.2.1 = Dq X (9 * k + 3 * s.2.2.2.2.val) * Sq X U n (9 * k + 3 * s.2.2.2.2.val) ∧
      (s.2.2.2.2.val < 3 → fv s.2.2.2.1 = U k ^ (3 * s.2.2.2.2.val) * fv s.2.2.1))
  · rintro ⟨x0, n0, d0, w0, b⟩ ⟨hb, hx0, hn0, hd0, hw0, hx0', hd0', hn0', hw0'⟩
    unfold ultrahonk_core.consistency.challenge_sum_loop0_loop0.body
    dsimp only at hb hx0 hn0 hd0 hw0 hx0' hd0' hn0' hw0' ⊢
    step with blocks_o as ⟨i, hi⟩
    split
    · have hb3 : b.val < 3 := by scalar_tac
      step with q3_o as ⟨f, hf, ef⟩
      step with mul_ff x0 f hx0 hf as ⟨nx, hnx, enx⟩
      step with sqr_f x0 hx0 as ⟨x2, hx2, ex2⟩
      step with d2_o as ⟨f1, hf1, ef1⟩
      step with fr_sub_lazy nx f1 hnx hf1 as ⟨d, hd, ed⟩
      step with d1_o as ⟨f2, hf2, ef2⟩
      step with mul_add_df x2 d x0 f2 hx2 hd hx0 hf2 as ⟨d1, hd1, ed1⟩
      step with fr_sub_lazy d1 one hd1 ho as ⟨d2, hd2, ed2⟩
      have hdv : fv d2 = blockDen (fv x0) := by
        rw [ed2, ed1, ex2, ed, enx, ef, ef1, ef2, ho', blockDen]
      step with mul_add_ff x2 p.a x0 p.b hx2 hpa hx0 hpb as ⟨m, hm, em⟩
      step with fr_add_lazy m p.c hm hpc as ⟨s, hs1, hs2, es⟩
      have hsv : fv s = blockNum (U k) (fv x0) := by rw [es, em, ex2, hp]
      step with mul_add_ds n0 d2 w0 s hn0 hd2 hw0 ⟨hs1, hs2⟩ as ⟨n1, hn1, en1⟩
      step with mul_od d0 d2 hd0 hd2 as ⟨dn1, hdn1, edn1⟩
      step as ⟨b1, hb1⟩
      obtain ⟨fN, fD⟩ := block_step X hX U n k (3 * b.val) hk (by omega) (fv n0) (fv d0) hd0'
        (by rw [hn0', hd0'])
      have hb1' : 9 * k + 3 * b1.val = 9 * k + 3 * b.val + 3 := by scalar_tac
      apply weight_o dn1 u3 w0 hdn1 hu3 hw0 (U k) hU3 b1 i (by scalar_tac) hi
        (fun w1 => ControlFlow.cont (nx, n1, dn1, w1, b1))
      intro w1 hw1 ew1
      dsimp only
      refine ⟨by scalar_tac, hnx, hn1, hdn1, hw1, ?_, ?_, ?_, ew1, by scalar_tac⟩
      · rw [enx, hx0', ef, hb1']; ring
      · rw [edn1, hdv, hx0', hb1', fD]
      · rw [en1, hdv, hsv, hw0' hb3, hx0', hb1', fN]
    · have : b.val = 3 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hx0' hd0' hn0'
      exact ⟨hx0, hn0, hd0, hx0', hd0', hn0'⟩
  · subst hw
    refine ⟨by simp, hx, hnm, hdn, hdn, ?_, ?_, ?_, ?_⟩ <;> simp [hx', hdn', hnm']

/-- `challenge_sum` returns `(Dp * Sp, Dp)` of `gemini_r` and the challenges. -/
theorem challenge_sum_o (x : A9) (hx : Valid x) (hX : fv x ^ 256 - 1 ≠ 0)
    (u : Array A9 25#usize) (hu : ∀ k < 25, Valid (u.val[k]!)) (n : Usize) (hn : n.val ≤ 25) :
    ultrahonk_core.consistency.challenge_sum x u n ⦃ num dn => Valid num ∧ Valid dn ∧
      fv dn = Dp (fv x) n.val ∧
      fv num = Dp (fv x) n.val * Sp (fv x) (fun k => fv (u.val[k]!)) n.val ⦄ := by
  unfold ultrahonk_core.consistency.challenge_sum ultrahonk_core.consistency.challenge_sum_loop0
  obtain ⟨h1, e1⟩ := one_spec
  obtain ⟨h0, e0⟩ := zero_o
  step with q_o as ⟨q, hq, eq⟩
  step with mul_ff x q hx hq as ⟨y, hy, ey⟩
  apply loop.spec_decr_nat (measure := fun s => n.val - s.2.2.2.val)
    (inv := fun s => s.2.2.2.val ≤ n.val ∧ Valid s.1 ∧ Valid s.2.1 ∧ Valid s.2.2.1 ∧
      fv s.1 = gi ^ (9 * s.2.2.2.val + 1) * fv x ∧ fv s.2.2.1 = Dq (fv x) (9 * s.2.2.2.val) ∧
      fv s.2.1 = Dq (fv x) (9 * s.2.2.2.val) *
        Sq (fv x) (fun k => fv (u.val[k]!)) n.val (9 * s.2.2.2.val))
  · rintro ⟨r0, n0, d0, k⟩ ⟨hk, hr0, hn0, hd0, hr0', hd0', hn0'⟩
    unfold ultrahonk_core.consistency.challenge_sum_loop0.body
    dsimp only at hk hr0 hn0 hd0 hr0' hd0' hn0' ⊢
    split
    · have hkn : k.val < n.val := by scalar_tac
      step as ⟨uk, huke⟩
      have huk' : uk = u.val[k.val]! := by rw [huke, getElem!_pos u.val k.val (by scalar_tac)]
      have huk : Valid uk := huk' ▸ hu k.val (by omega)
      step with sqr_f uk huk as ⟨u2, hu2, eu2⟩
      step with mul_ff u2 uk hu2 huk as ⟨u3, hu3, eu3⟩
      step with numerator_o uk u2 huk hu2 eu2 as ⟨p, hpa, hpb, hpc, hp⟩
      step with clone_o d0 as ⟨w, hw⟩
      step with inner_o _ u3 p h1 e1 hu3 hpa hpb hpc (fv x) hX (fun k => fv (u.val[k]!)) n.val
        k.val hkn (by rw [eu3, eu2, huk']; ring) (by rw [← huk']; exact hp) r0 n0 d0 w hr0 hn0 hd0
        hw hr0' hd0' hn0' as ⟨r1, n1, d1, hr1, hn1, hd1, hr1', hd1', hn1'⟩
      step as ⟨k1, hk1⟩
      have e9 : 9 * k1.val = 9 * k.val + 9 := by scalar_tac
      refine ⟨by scalar_tac, hr1, hn1, hd1, by rw [e9]; exact hr1', by rw [e9]; exact hd1',
        by rw [e9]; exact hn1', by scalar_tac⟩
    · have : k.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hd0' hn0'
      exact ⟨hn0, hd0, hd0', hn0'⟩
  · refine ⟨by simp, hy, h0, h1, by simp [ey, eq, mul_comm], by simp [Dq, e1],
      by simp [Dq, Sq, e0]⟩

end Consistency.Core
