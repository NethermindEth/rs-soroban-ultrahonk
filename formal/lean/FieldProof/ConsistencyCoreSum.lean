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

/-- The coefficient update: `u_k^j` from `u_k^(j-1)`. -/
theorem coeff_o (cf uk : A9) (hcf : Valid cf) (huk : Valid uk) (j : Usize) (y : F)
    (hcf' : fv cf = y ^ (j.val - 1)) (huk' : fv uk = y) :
    (if j > 0#usize then ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0FrFr.mul cf uk
      else ok cf) ⦃ c => Valid c ∧ fv c = y ^ j.val ⦄ := by
  split
  · rename_i h
    have hj : 0 < j.val := by scalar_tac
    apply spec_mono (mul_o cf uk hcf huk)
    rintro c ⟨hc, hc'⟩
    refine ⟨hc, ?_⟩
    rw [hc', hcf', huk', ← pow_succ, Nat.sub_add_cancel hj]
  · rename_i h
    have hj : j.val = 0 := by scalar_tac
    simp only [spec_ok]
    refine ⟨hcf, ?_⟩
    rw [hcf', hj]

/-- The inner loop adds round `k`: indices `9k + 1 .. 9k + 9`. -/
theorem inner_o (one uk : A9) (ho : Valid one) (ho' : fv one = 1) (huk : Valid uk) (X : F)
    (hX : X ^ 256 - 1 ≠ 0) (U : ℕ → F) (n k : ℕ) (hk : k < n) (hUk : fv uk = U k)
    (rr nm dn : A9) (hrr : Valid rr) (hnm : Valid nm) (hdn : Valid dn)
    (hrr' : fv rr = gi ^ (9 * k) * X) (hdn' : fv dn = Dq X (9 * k))
    (hnm' : fv nm = Dq X (9 * k) * Sq X U n (9 * k)) :
    ultrahonk_core.consistency.challenge_sum_loop0_loop0 rr nm dn one uk
      ultrahonk_core.field.Fr.ONE 0#usize ⦃ rr1 nm1 dn1 =>
        Valid rr1 ∧ Valid nm1 ∧ Valid dn1 ∧ fv rr1 = gi ^ (9 * k + 9) * X ∧
        fv dn1 = Dq X (9 * k + 9) ∧ fv nm1 = Dq X (9 * k + 9) * Sq X U n (9 * k + 9) ⦄ := by
  unfold ultrahonk_core.consistency.challenge_sum_loop0_loop0
  obtain ⟨h1, e1⟩ := one_spec
  apply loop.spec_decr_nat (measure := fun s => 9 - s.2.2.2.2.val)
    (inv := fun s => s.2.2.2.2.val ≤ 9 ∧ Valid s.1 ∧ Valid s.2.1 ∧ Valid s.2.2.1 ∧
      Valid s.2.2.2.1 ∧ fv s.1 = gi ^ (9 * k + s.2.2.2.2.val) * X ∧
      fv s.2.2.1 = Dq X (9 * k + s.2.2.2.2.val) ∧
      fv s.2.1 = Dq X (9 * k + s.2.2.2.2.val) * Sq X U n (9 * k + s.2.2.2.2.val) ∧
      fv s.2.2.2.1 = U k ^ (s.2.2.2.2.val - 1))
  · rintro ⟨r0, n0, d0, c0, j⟩ ⟨hj, hr0, hn0, hd0, hc0, hr0', hd0', hn0', hc0'⟩
    unfold ultrahonk_core.consistency.challenge_sum_loop0_loop0.body
    simp only [ultrahonk_core.types.LIBRA_UNIVARIATES_LENGTH]
    dsimp only at hj hr0 hn0 hd0 hc0 hr0' hd0' hn0' hc0' ⊢
    split
    · have hj9 : j.val < 9 := by scalar_tac
      step with coeff_o c0 uk hc0 huk j (U k) hc0' hUk as ⟨c1, hc1, hc1'⟩
      step with generator_inverse_o as ⟨f, hf, hf'⟩
      step with mul_o r0 f hr0 hf as ⟨r1, hr1, hr1'⟩
      step with fr_sub_lazy r1 one hr1 ho as ⟨d, hd, hd'⟩
      have hdv : fv d = den X (9 * k + j.val + 1) := by
        rw [hd', hr1', hr0', hf', ho', den, pow_succ]; ring
      step with mul_add_o n0 d c1 d0 hn0 hd hc1 hd0 as ⟨n1, hn1, hn1'⟩
      step with mul_od d0 d hd0 hd as ⟨d1, hd1, hd1'⟩
      step as ⟨j1, hj1⟩
      obtain ⟨fN, fD⟩ := frac_step X hX U n (9 * k + j.val) (fv n0) (fv d0) (fv c1) hd0'
        (by rw [hn0', hd0']) (by rw [hc1', lam_step U hk hj9])
      have hj1' : 9 * k + j1.val = 9 * k + j.val + 1 := by scalar_tac
      refine ⟨by scalar_tac, hr1, hn1, hd1, hc1, ?_, ?_, ?_, ?_, by scalar_tac⟩
      · rw [hr1', hr0', hf', hj1', pow_succ]; ring
      · rw [hd1', hdv, hj1', fD]
      · rw [hn1', hdv, hj1', fN]
      · rw [hc1', show j1.val - 1 = j.val by scalar_tac]
    · have : j.val = 9 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hr0' hd0' hn0'
      exact ⟨hr0, hn0, hd0, hr0', hd0', hn0'⟩
  · refine ⟨by simp, hrr, hnm, hdn, h1, ?_, ?_, ?_, ?_⟩ <;> simp [hrr', hdn', hnm', e1]

/-- `challenge_sum` returns `(Dp * Sp, Dp)` of `gemini_r` and the challenges. -/
theorem challenge_sum_o (x : A9) (hx : Valid x) (hX : fv x ^ 256 - 1 ≠ 0)
    (u : Array A9 25#usize) (hu : ∀ k < 25, Valid (u.val[k]!)) (n : Usize) (hn : n.val ≤ 25) :
    ultrahonk_core.consistency.challenge_sum x u n ⦃ num dn => Valid num ∧ Valid dn ∧
      fv dn = Dp (fv x) n.val ∧
      fv num = Dp (fv x) n.val * Sp (fv x) (fun k => fv (u.val[k]!)) n.val ⦄ := by
  unfold ultrahonk_core.consistency.challenge_sum ultrahonk_core.consistency.challenge_sum_loop0
  obtain ⟨h1, e1⟩ := one_spec
  obtain ⟨h0, e0⟩ := zero_o
  step with clone_o x as ⟨rr, hrr⟩
  apply loop.spec_decr_nat (measure := fun s => n.val - s.2.2.2.val)
    (inv := fun s => s.2.2.2.val ≤ n.val ∧ Valid s.1 ∧ Valid s.2.1 ∧ Valid s.2.2.1 ∧
      fv s.1 = gi ^ (9 * s.2.2.2.val) * fv x ∧ fv s.2.2.1 = Dq (fv x) (9 * s.2.2.2.val) ∧
      fv s.2.1 = Dq (fv x) (9 * s.2.2.2.val) *
        Sq (fv x) (fun k => fv (u.val[k]!)) n.val (9 * s.2.2.2.val))
  · rintro ⟨r0, n0, d0, k⟩ ⟨hk, hr0, hn0, hd0, hr0', hd0', hn0'⟩
    unfold ultrahonk_core.consistency.challenge_sum_loop0.body
    dsimp only at hk hr0 hn0 hd0 hr0' hd0' hn0' ⊢
    split
    · have hkn : k.val < n.val := by scalar_tac
      step as ⟨uk, huke⟩
      have huk' : uk = u.val[k.val]! := by rw [huke, getElem!_pos u.val k.val (by scalar_tac)]
      step with inner_o _ uk h1 e1 (huk' ▸ hu k.val (by omega)) (fv x) hX
        (fun k => fv (u.val[k]!)) n.val k.val hkn (by rw [huk']) r0 n0 d0 hr0 hn0 hd0 hr0' hd0'
        hn0' as ⟨r1, n1, d1, hr1, hn1, hd1, hr1', hd1', hn1'⟩
      step as ⟨k1, hk1⟩
      have e9 : 9 * k1.val = 9 * k.val + 9 := by scalar_tac
      refine ⟨by scalar_tac, hr1, hn1, hd1, by rw [e9]; exact hr1', by rw [e9]; exact hd1',
        by rw [e9]; exact hn1', by scalar_tac⟩
    · have : k.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hd0' hn0'
      exact ⟨hn0, hd0, hd0', hn0'⟩
  · refine ⟨by simp, hrr ▸ hx, h0, h1, by simp [hrr], by simp [Dq, e1], by simp [Dq, Sq, e0]⟩

end Consistency.Core
