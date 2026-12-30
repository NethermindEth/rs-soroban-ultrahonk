import FieldProof.ClaimsBase
/-! `mont_pow` by square-and-multiply. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Claims

/-- `x` is the Montgomery form of `a^k`: `x * 2^(261 k) = a^k * 2^261` modulo `r`. -/
def Pow (a x : Array U32 9#usize) (k : ℕ) : Prop :=
  (value x : ZMod r) * 2^(261*k) = (value a : ZMod r)^k * 2^261

theorem unit261 : IsUnit ((2 : ZMod r)^261) := by
  have := (ZMod.isUnit_iff_coprime (2^261) r).mpr Products.coprime_r.symm
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem pow_one' (a : Array U32 9#usize) : Pow a a 1 := by
  unfold Pow; ring

theorem pow_R (a : Array U32 9#usize) : Pow a ultrahonk_core.field.mont.R 0 := by
  unfold Pow; rw [Products.value_R]; push_cast [ZMod.natCast_mod]; ring

theorem valid_R : Valid ultrahonk_core.field.mont.R :=
  ⟨Products.limbs29_R, by rw [Products.value_R]; have := lt_r_of_mod (2^261); omega⟩

theorem sqr_step {a x c : Array U32 9#usize} {k : ℕ} (hP : Pow a x k)
    (hc : value c * 2^261 ≡ value x * value x [MOD r]) : Pow a c (2*k) := by
  unfold Pow at *
  rw [modEq_iff_cast] at hc; push_cast at hc
  apply (unit261.mul_left_inj).mp
  rw [show 261*(2*k) = 261*k + 261*k by ring, pow_add, show 2*k = k + k by ring, pow_add]
  linear_combination (2^(261*k) * 2^(261*k)) * hc +
    ((value x : ZMod r) * 2^(261*k) + (value a : ZMod r)^k * 2^261) * hP

theorem mul_step {a x y c : Array U32 9#usize} {m k : ℕ} (hx : Pow a x m) (hy : Pow a y k)
    (hc : value c * 2^261 ≡ value x * value y [MOD r]) : Pow a c (m + k) := by
  unfold Pow at *
  rw [modEq_iff_cast] at hc; push_cast at hc
  apply (unit261.mul_left_inj).mp
  rw [mul_add, pow_add, pow_add]
  linear_combination (2^(261*m) * 2^(261*k)) * hc + ((value y : ZMod r) * 2^(261*k)) * hx +
    ((value a : ZMod r)^m * 2^261) * hy

theorem and_one (e i : U64) (h : i.val = e.val &&& (1#u64).val) : i.val = e.val % 2 := by
  rw [h, ← Nat.and_one_is_mod]; rfl

theorem pow_loop0 (a b : Array U32 9#usize) (e : U64) (exp : ℕ) (hb : Valid b) (he : e.val ≠ 0)
    (k : ℕ) (hP : Pow a b k) (hk : e.val * k = exp) :
    ultrahonk_core.field.mont.mont_pow_loop0 b e ⦃ b1 e1 =>
      Valid b1 ∧ e1.val % 2 = 1 ∧ ∃ k, Pow a b1 k ∧ e1.val * k = exp ⦄ := by
  unfold ultrahonk_core.field.mont.mont_pow_loop0
  apply loop.spec_decr_nat (measure := fun p => p.2.val)
    (inv := fun p => Valid p.1 ∧ p.2.val ≠ 0 ∧ ∃ k, Pow a p.1 k ∧ p.2.val * k = exp)
  · rintro ⟨b, e⟩ ⟨hb, he, k, hP, hk⟩
    dsimp only at hb he hP hk
    unfold ultrahonk_core.field.mont.mont_pow_loop0.body
    step as ⟨i, hi⟩
    rw [UScalar.val_and] at hi
    replace hi := and_one e i hi
    split
    · rename_i h0
      have h0' : e.val % 2 = 0 := by rw [← hi, h0]; rfl
      apply WP.spec_bind (Products.mont_sqr_valid b hb); rintro b1 ⟨hb1, eb1⟩
      step as ⟨e1, he1⟩
      have ee : e1.val = e.val / 2 := by rw [he1]; simp [Nat.shiftRight_eq_div_pow]
      refine ⟨hb1, by omega, ⟨2 * k, sqr_step hP eb1, ?_⟩, by omega⟩
      rw [ee, ← hk]
      have := Nat.div_add_mod e.val 2
      rw [h0'] at this
      have h2 : 2 * (e.val / 2) = e.val := by omega
      calc e.val / 2 * (2 * k) = (2 * (e.val / 2)) * k := by ring
        _ = e.val * k := by rw [h2]
    · rename_i h0
      simp only [WP.spec_ok]
      have h1 : e.val % 2 ≠ 0 := by
        intro h; apply h0; apply UScalar.eq_of_val_eq; rw [hi, h]; rfl
      exact ⟨hb, by omega, k, hP, hk⟩
  · exact ⟨hb, he, k, hP, hk⟩

theorem pow_loop1 (a b c : Array U32 9#usize) (e : U64) (exp : ℕ) (hb : Valid b) (hc : Valid c)
    (k m : ℕ) (hPb : Pow a b k) (hPc : Pow a c m) (hk : exp = m + e.val * (2 * k)) :
    ultrahonk_core.field.mont.mont_pow_loop1 b e c ⦃ o => Valid o ∧ Pow a o exp ⦄ := by
  unfold ultrahonk_core.field.mont.mont_pow_loop1
  apply loop.spec_decr_nat (measure := fun p => p.2.1.val)
    (inv := fun p => Valid p.1 ∧ Valid p.2.2 ∧
      ∃ k m, Pow a p.1 k ∧ Pow a p.2.2 m ∧ exp = m + p.2.1.val * (2 * k))
  · rintro ⟨b, e, c⟩ ⟨hb, hc, k, m, hPb, hPc, hk⟩
    dsimp only at hb hc hPb hPc hk
    unfold ultrahonk_core.field.mont.mont_pow_loop1.body
    dsimp only
    split
    · rename_i hne
      have hne' : e.val ≠ 0 := by
        intro h
        have : e = 0#u64 := UScalar.eq_of_val_eq (by rw [h]; rfl)
        simp [this] at hne
      apply WP.spec_bind (Products.mont_sqr_valid b hb); rintro b1 ⟨hb1, eb1⟩
      have hP1 := sqr_step hPb eb1
      step as ⟨i, hi⟩
      rw [UScalar.val_and] at hi
      replace hi := and_one e i hi
      have hd := Nat.div_add_mod e.val 2
      apply WP.spec_bind (Pₘ := fun c1 => Valid c1 ∧ Pow a c1 (m + e.val % 2 * (2 * k)))
      · split
        · rename_i h1
          have h1' : e.val % 2 = 1 := by rw [← hi, h1]; rfl
          apply WP.spec_mono (Products.mont_mul_spec c b1 hc hb1)
          rintro c1 ⟨hc1, ec1⟩
          refine ⟨hc1, ?_⟩
          rw [h1', one_mul]
          exact mul_step hPc hP1 ec1
        · rename_i h1
          have h1' : e.val % 2 = 0 := by
            have : e.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
            by_contra hn
            apply h1; apply UScalar.eq_of_val_eq; rw [hi]; simp; omega
          simp only [WP.spec_ok, h1', zero_mul, add_zero]
          exact ⟨hc, hPc⟩
      · rintro c1 ⟨hc1, hPc1⟩
        step as ⟨e1, he1⟩
        have ee : e1.val = e.val / 2 := by rw [he1]; simp [Nat.shiftRight_eq_div_pow]
        refine ⟨hb1, hc1, ⟨2 * k, m + e.val % 2 * (2 * k), hP1, hPc1, ?_⟩, by omega⟩
        rw [ee, hk]
        calc m + e.val * (2 * k) = m + (2 * (e.val / 2) + e.val % 2) * (2 * k) := by rw [hd]
          _ = m + e.val % 2 * (2 * k) + e.val / 2 * (2 * (2 * k)) := by ring
    · rename_i he
      have he' : e.val = 0 := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at he
        rw [he]; rfl
      simp only [WP.spec_ok]
      rw [he', zero_mul, add_zero] at hk
      rw [hk]; exact ⟨hc, hPc⟩
  · exact ⟨hb, hc, k, m, hPb, hPc, hk⟩

theorem mont_pow_spec (a : Array U32 9#usize) (exp : U64) (ha : Valid a) :
    ultrahonk_core.field.mont.mont_pow a exp ⦃ o => Valid o ∧ Pow a o exp.val ⦄ := by
  unfold ultrahonk_core.field.mont.mont_pow
  split
  · rename_i h0
    simp only [WP.spec_ok]
    rw [h0]
    exact ⟨valid_R, pow_R a⟩
  · rename_i h0
    have h0' : exp.val ≠ 0 := by
      intro h; apply h0; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
    apply WP.spec_bind (pow_loop0 a a exp exp.val ha h0' 1 (pow_one' a) (by ring))
    rintro ⟨b, e⟩ ⟨hb, he, k, hP, hk⟩
    step as ⟨e1, he1⟩
    have ee : e1.val = e.val / 2 := by rw [he1]; simp [Nat.shiftRight_eq_div_pow]
    apply pow_loop1 a b b e1 exp.val hb hb k k hP hP
    rw [ee, ← hk]
    have hd := Nat.div_add_mod e.val 2
    rw [he] at hd
    calc e.val * k = (2 * (e.val / 2) + 1) * k := by rw [hd]
      _ = k + e.val / 2 * (2 * k) := by ring

end Claims
