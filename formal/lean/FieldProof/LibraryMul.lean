import FieldProof.LibraryShift
/-! crypto-bigint schoolbook multiplication on four words. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Library

abbrev U4 := crypto_bigint.uint.Uint 4#usize

/-- Word `k` of the eight-word number `lo + 2^256 * hi`. -/
def T (lo hi : U4) (k : ℕ) : ℕ := if k < 4 then W lo.limbs k else W hi.limbs (k - 4)
/-- Value of the first `n` words of `lo + 2^256 * hi`. -/
def tN (lo hi : U4) (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, T lo hi k * 2^(64*k)

theorem tN_succ (lo hi : U4) (n : ℕ) : tN lo hi (n+1) = tN lo hi n + T lo hi n * 2^(64*n) := by
  simp [tN, Finset.sum_range_succ]

theorem tN_four (lo hi : U4) : tN lo hi 4 = u256 lo := by
  simp [tN, T, Finset.sum_range_succ, u256_eq, wN_four]

theorem tN_eight (lo hi : U4) : tN lo hi 8 = u256 lo + 2^256 * u256 hi := by
  simp [tN, T, Finset.sum_range_succ, u256_eq, wN_four]; ring

theorem tN_congr (lo hi lo' hi' : U4) (n : ℕ) (h : ∀ k < n, T lo' hi' k = T lo hi k) :
    tN lo' hi' n = tN lo hi n := by
  unfold tN
  exact Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]

theorem T_set_lo (lo hi : U4) (p : Usize) (v : U64) (hp : p.val < 4) (k : ℕ) :
    T ⟨lo.limbs.set p v⟩ hi k = if k = p.val then v.val else T lo hi k := by
  unfold T
  by_cases e : k = p.val
  · subst e; simp only [ite_eq_left hp]; exact W_set_eq _ _ _ hp
  · rw [ite_eq_right e]; split
    · exact W_set_ne _ _ _ _ e
    · rfl

theorem T_set_hi (lo hi : U4) (p q : Usize) (v : U64) (hq : q.val = p.val - 4) (hp : 4 ≤ p.val)
    (hp8 : p.val < 8) (k : ℕ) :
    T lo ⟨hi.limbs.set q v⟩ k = if k = p.val then v.val else T lo hi k := by
  unfold T
  by_cases e : k = p.val
  · subst e; rw [ite_eq_right (by omega), ite_eq_left rfl, ← hq]; exact W_set_eq _ _ _ (by simp; omega)
  · rw [ite_eq_right e]; split
    · rfl
    · exact W_set_ne _ _ _ _ (by omega)

theorem mul_inner_spec (x y lo0 hi0 : U4) (i : Usize) (hi : i.val < 4) :
    crypto_bigint.uint.mul.Uint.mul_wide_loop0_loop0 x y i lo0 hi0 0#usize 0#u64
      ⦃ r => r.1 = x ∧ r.2.1 = y ∧ r.2.2.2.2.1.val = 4 ∧
        tN r.2.2.1 r.2.2.2.1 (i.val+4) + r.2.2.2.2.2.val * 2^(64*(i.val+4))
          = tN lo0 hi0 (i.val+4) + W x.limbs i * u256 y * 2^(64*i.val) ⦄ := by
  unfold crypto_bigint.uint.mul.Uint.mul_wide_loop0_loop0
  apply loop.spec_decr_nat (measure := fun s => 4 - s.2.2.1.val)
    (inv := fun (lo, hi, j, c) => j.val ≤ 4 ∧
      (∀ k, i.val + j.val ≤ k → T lo hi k = T lo0 hi0 k) ∧
      tN lo hi (i.val + j.val) + c.val * 2^(64*(i.val+j.val))
        = tN lo0 hi0 (i.val + j.val) + W x.limbs i * wN y.limbs j.val * 2^(64*i.val))
  · rintro ⟨lo, hi', j, c⟩ ⟨hj, hT, hv⟩
    unfold crypto_bigint.uint.mul.Uint.mul_wide_loop0_loop0.body
    dsimp only
    split
    · have hj4 : j.val < 4 := by scalar_tac
      step as ⟨p, hp⟩
      have hp8 : p.val < 8 := by omega
      -- Both branches write `n` at position `p` with `n + 2^64 c' = T p + x_i * y_j + c`.
      apply WP.spec_bind (Pₘ := fun (r : U4 × U4 × U64) =>
        ∃ n : U64, (∀ k, T r.1 r.2.1 k = if k = p.val then n.val else T lo hi' k) ∧
          n.val + 2^64 * r.2.2.val = T lo hi' p.val + W x.limbs i * W y.limbs j + c.val)
      · split
        · rename_i hge
          have hp4 : 4 ≤ p.val := by scalar_tac
          step as ⟨q, hq⟩
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          step as ⟨d, hd⟩
          step as ⟨n, c', hn⟩
          step as ⟨l', hl'⟩
          refine ⟨n, fun k => ?_, ?_⟩
          · rw [hl']; exact T_set_hi _ _ _ _ _ hq hp4 hp8 k
          · rw [hn, ha, hb, hd, W_get, W_get, W_get]
            unfold T; rw [ite_eq_right (by omega), hq]
        · rename_i hlt
          have hp4 : p.val < 4 := by scalar_tac
          step as ⟨a, ha⟩
          step as ⟨b, hb⟩
          step as ⟨d, hd⟩
          step as ⟨n, c', hn⟩
          step as ⟨l', hl'⟩
          refine ⟨n, fun k => ?_, ?_⟩
          · rw [hl']; exact T_set_lo _ _ _ _ hp4 k
          · rw [hn, ha, hb, hd, W_get, W_get, W_get]
            unfold T; rw [ite_eq_left hp4]
      · rintro ⟨lo', hi'', c'⟩ ⟨n, hT', hn⟩
        step as ⟨j', hj'⟩
        dsimp only at hT' hn ⊢
        refine ⟨by omega, ?_, ?_, by omega⟩
        · intro k hk
          rw [hT' k, ite_eq_right (by omega)]; exact hT k (by omega)
        · have e1 : i.val + j'.val = p.val + 1 := by omega
          have e2 : p.val = i.val + j.val := by omega
          have hTp := hT p.val (by omega)
          rw [e1, tN_succ, tN_succ, hT' p.val, ite_eq_left rfl]
          rw [tN_congr lo hi' lo' hi'' p.val (fun k hk => by rw [hT' k, ite_eq_right (by omega)])]
          rw [hj', wN_succ]
          rw [hTp] at hn
          rw [← e2] at hv
          have Q : 2^(64*p.val) = 2^(64*i.val) * 2^(64*j.val) := by
            rw [← pow_add, e2, Nat.mul_add]
          have P : 2^(64*(p.val+1)) = 2^64 * (2^(64*i.val) * 2^(64*j.val)) := by
            rw [Nat.mul_succ, pow_add, Nat.mul_comm, Q]
          rw [P, Q]
          rw [Q] at hv
          generalize 2^(64*i.val) = A at *
          generalize 2^(64*j.val) = B at *
          linear_combination hv + A * B * hn
    · have hj4 : j.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      rw [hj4] at hv
      exact ⟨trivial, trivial, hj4, by rw [hv, u256_eq]⟩
  · refine ⟨by simp, fun k _ => rfl, ?_⟩
    simp [wN_zero]

theorem mul_wide_spec (x y : U4) :
    crypto_bigint.uint.mul.Uint.mul_wide x y ⦃ lo hi =>
      u256 lo + 2^256 * u256 hi = u256 x * u256 y ⦄ := by
  unfold crypto_bigint.uint.mul.Uint.mul_wide crypto_bigint.uint.mul.Uint.mul_wide_loop0
  step as ⟨lo, hlo⟩
  step as ⟨hi, hhi⟩
  apply WP.spec_mono (P₀ := fun (r : U4 × U4) => tN r.1 r.2 8 = u256 x * u256 y)
  · apply loop.spec_decr_nat (measure := fun s => 4 - s.2.2.1.val)
      (inv := fun (s, t, i, lo, hi) => s = x ∧ t = y ∧ i.val ≤ 4 ∧
        tN lo hi (i.val + 4) = wN x.limbs i.val * u256 y)
    · rintro ⟨s, t, i, lo1, hi1⟩ ⟨rfl, rfl, hi4, hv⟩
      unfold crypto_bigint.uint.mul.Uint.mul_wide_loop0.body crypto_bigint.limb.Limb.ZERO
      dsimp only
      split
      · have hi4' : i.val < 4 := by scalar_tac
        apply WP.spec_bind (mul_inner_spec s t lo1 hi1 i hi4')
        rintro ⟨s', t', lo2, hi2, j, c⟩ ⟨rfl, rfl, hj, hin⟩
        dsimp only at hin hj ⊢
        step as ⟨p, hp⟩
        have hp4 : p.val = i.val + 4 := by omega
        rw [ite_eq_left (by scalar_tac)]
        step as ⟨q, hq⟩
        step as ⟨l', hl'⟩
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        have hT : ∀ k, T lo2 ⟨l'⟩ k = if k = p.val then c.val else T lo2 hi2 k := by
          intro k; rw [hl']; exact T_set_hi _ _ _ _ _ hq (by omega) (by omega) k
        rw [show i'.val + 4 = p.val + 1 by omega, tN_succ, hT, ite_eq_left rfl,
          tN_congr lo2 hi2 lo2 ⟨l'⟩ p.val (fun k hk => by rw [hT, ite_eq_right (by omega)]), hp4,
          hin, hv, hi', wN_succ]
        ring
      · have : i.val = 4 := by scalar_tac
        simp only [WP.spec_ok]
        rw [this] at hv; rw [hv]; rfl
    · refine ⟨rfl, rfl, by simp, ?_⟩
      simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
      rw [tN_four, u256_of_zero _ hlo]; simp [wN_zero]
  · rintro ⟨lo, hi⟩ h
    show u256 lo + 2^256 * u256 hi = u256 x * u256 y
    rw [← tN_eight]; exact h

@[step] theorem mul_wide_step (x y : U4) :
    crypto_bigint.uint.mul.Uint.mul_wide x y ⦃ r =>
      u256 r.1 + 2^256 * u256 r.2 = u256 x * u256 y ⦄ :=
  WP.spec_mono (mul_wide_spec x y) fun ⟨_, _⟩ h => h

@[step] theorem wrapping_mul_spec (x y : U4) :
    crypto_bigint.uint.mul.Uint.wrapping_mul x y ⦃ z => u256 z = u256 x * u256 y % 2^256 ⦄ := by
  unfold crypto_bigint.uint.mul.Uint.wrapping_mul
  step with mul_wide_spec as ⟨lo, hi, h⟩
  have := u256_lt lo
  rw [← h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]

end Library
