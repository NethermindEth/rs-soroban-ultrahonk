import FieldProof.Mathlib
import FieldProof.Defs
/-! The BN254 scalar modulus `r` is prime.

The proof is a Pratt certificate. Each node applies Lucas's test (`lucas_primality`) with a
generator and the factorisation of `p - 1`. The kernel checks each modular power with
`powMod`, which takes about 256 steps on GMP-backed `Nat` literals. Primes below `2 · 10^6`
are closed by `norm_num`. -/

namespace Pratt

/-- `acc * b ^ e`, reduced modulo `m` at each step; reads at most `fuel` bits of `e`. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

/-- `b ^ e % m` by square-and-multiply. Equal to `b ^ e % m` when `e < 2 ^ 256`. -/
def powMod (b e m : ℕ) : ℕ := powModAux m 256 b e 1 % m

theorem powModAux_mod (m : ℕ) :
    ∀ fuel b e acc, e < 2 ^ fuel → powModAux m fuel b e acc % m = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    obtain rfl : e = 0 := by simpa using he
    simp [powModAux]
  | succ n ih =>
    intro b e acc he
    have hlt : e / 2 < 2 ^ n := by rw [pow_succ] at he; omega
    simp only [powModAux]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ _ hlt]
      have he2 : e = 2 * (e / 2) + 1 := by omega
      change _ ≡ _ [MOD m]
      calc acc * b % m * (b * b % m) ^ (e / 2) ≡ acc * b * (b * b) ^ (e / 2) [MOD m] :=
            (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
        _ = acc * b ^ (2 * (e / 2) + 1) := by ring
        _ = acc * b ^ e := by rw [← he2]
    · rw [ih _ _ _ hlt]
      have he2 : e = 2 * (e / 2) := by omega
      change _ ≡ _ [MOD m]
      calc acc * (b * b % m) ^ (e / 2) ≡ acc * (b * b) ^ (e / 2) [MOD m] :=
            (Nat.ModEq.refl _).mul ((Nat.mod_modEq _ _).pow _)
        _ = acc * b ^ (2 * (e / 2)) := by ring
        _ = acc * b ^ e := by rw [← he2]

theorem powMod_eq (b e m : ℕ) (he : e < 2 ^ 256) : powMod b e m = b ^ e % m := by
  rw [powMod, powModAux_mod m 256 b e 1 he, one_mul]

/-- `(g : ZMod p) ^ e = 1` exactly when `g ^ e % p = 1`, for `p > 1`. -/
theorem zmod_pow_eq_one_iff {p : ℕ} (hp : 1 < p) (g e : ℕ) :
    (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Every prime divisor of `∏ q ^ k` over `L` is a `q` of `L`, if each `q` is prime. -/
theorem mem_of_prime_dvd (L : List (ℕ × ℕ)) (hpr : ∀ x ∈ L, x.1.Prime) (q : ℕ)
    (hq : q.Prime) (hd : q ∣ (L.map fun x => x.1 ^ x.2).prod) : ∃ x ∈ L, x.1 = q := by
  obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact ⟨x, hx, ((Nat.prime_dvd_prime_iff_eq hq (hpr x hx)).1 (hq.dvd_of_dvd_pow hqa)).symm⟩

/-- Lucas's test with a factorisation `L` of `p - 1` as pairs `(q, k)` for `q ^ k`. -/
theorem prime_of_cert (p g : ℕ) (L : List (ℕ × ℕ)) (hp : 1 < p) (hsize : p ≤ 2 ^ 256)
    (hprod : (L.map fun x => x.1 ^ x.2).prod = p - 1) (hpr : ∀ x ∈ L, x.1.Prime)
    (hpow : powMod g (p - 1) p = 1) (hnot : ∀ x ∈ L, powMod g ((p - 1) / x.1) p ≠ 1) :
    p.Prime := by
  have hlt : ∀ e ≤ p - 1, e < 2 ^ 256 := fun e he => by omega
  apply lucas_primality p (g : ZMod p)
  · rw [zmod_pow_eq_one_iff hp, ← powMod_eq _ _ _ (hlt _ le_rfl), hpow]
  · intro q hq hqd h
    rw [← hprod] at hqd
    obtain ⟨x, hx, rfl⟩ := mem_of_prime_dvd L hpr q hq hqd
    rw [zmod_pow_eq_one_iff hp, ← powMod_eq _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
    exact hnot x hx h


/-! Certificates for the prime factors above `2 · 10^6`, smallest first. -/

-- `decide` on `powMod` unfolds about 256 nested steps.
set_option maxRecDepth 8000

theorem prime_639533339 : Nat.Prime 639533339 :=
  prime_of_cert 639533339 2
    [(2, 1), (229, 1), (853, 1), (1637, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide) (by decide)

theorem prime_65865678001877903 : Nat.Prime 65865678001877903 :=
  prime_of_cert 65865678001877903 5
    [(2, 1), (83, 1), (379, 1), (1637, 1), (639533339, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_639533339⟩)
    (by decide) (by decide)

theorem prime_13818364434197438864469338081 : Nat.Prime 13818364434197438864469338081 :=
  prime_of_cert 13818364434197438864469338081 3
    [(2, 5), (5, 1), (823, 1), (1593227, 1), (65865678001877903, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_65865678001877903⟩)
    (by decide) (by decide)

theorem prime_12048837557 : Nat.Prime 12048837557 :=
  prime_of_cert 12048837557 2
    [(2, 2), (7, 2), (661, 1), (93001, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide) (by decide)

theorem prime_5156902474397 : Nat.Prime 5156902474397 :=
  prime_of_cert 5156902474397 2
    [(2, 2), (107, 1), (12048837557, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, prime_12048837557⟩)
    (by decide) (by decide)

theorem prime_1670836401704629 : Nat.Prime 1670836401704629 :=
  prime_of_cert 1670836401704629 2
    [(2, 2), (3, 4), (5156902474397, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, prime_5156902474397⟩)
    (by decide) (by decide)

theorem prime_405928799 : Nat.Prime 405928799 :=
  prime_of_cert 405928799 22
    [(2, 1), (11, 1), (3691, 1), (4999, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide) (by decide)

end Pratt

set_option maxRecDepth 8000 in
open Pratt in
/-- The BN254 scalar modulus is prime. Generator 5; `r - 1 = 2^28 · 3^2 · 13 · 29 · 983 ·
11003 · 237073 · 405928799 · 1670836401704629 · 13818364434197438864469338081`. -/
theorem r_prime : Nat.Prime r :=
  prime_of_cert r 5
    [(2, 28), (3, 2), (13, 1), (29, 1), (983, 1), (11003, 1), (237073, 1), (405928799, 1),
      (1670836401704629, 1), (13818364434197438864469338081, 1)]
    (by decide) (by decide) (by decide)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, prime_405928799, prime_1670836401704629,
          prime_13818364434197438864469338081⟩)
    (by decide) (by decide)

instance fact_r_prime : Fact (Nat.Prime r) := ⟨r_prime⟩

/-- `ZMod r` is a field through `fact_r_prime`. -/
example : Field (ZMod r) := inferInstance
