import FieldProof.ConsistencyRefMain
/-! Field model of develop's Shplemini batch opening (`batch_opening_claim` and `g1_msm` in
develop's `shplemini.rs`): the MSM terms or the error, as a function of the stage inputs.
Each value follows develop's order of operations; slot `i` of the MSM has the closed forms
`point i` and `scalar i`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

namespace Shplemini

open Sumcheck (F)

/-- A G1 point as the proof and the key hold it: the 64 bytes `x || y`. -/
abbrev Point := Array U8 64#usize

/-- The field inputs of the stage. Index functions read entries past the end as anything. -/
structure Scalars where
  /-- `true` for a ZK proof. -/
  zk : Bool
  /-- `log_circuit_size`. -/
  n : ℕ
  /-- `sumcheck_evaluations`, 41 entries. -/
  e : ℕ → F
  /-- `gemini_a_evaluations`, 25 entries. -/
  a : ℕ → F
  /-- `sumcheck_u_challenges`, 25 entries. -/
  u : ℕ → F
  /-- `rho`. -/
  rho : F
  /-- `gemini_r`. -/
  R : F
  /-- `shplonk_nu`. -/
  nu : F
  /-- `shplonk_z`. -/
  z : F
  /-- `gemini_masking_eval`; used only when `zk`. -/
  me : F
  /-- `libra_poly_evals`, 4 entries; used only when `zk`. -/
  L : ℕ → F
  /-- `libra_evaluation`; used only when `zk`. -/
  le : F

/-- The points of the stage. -/
structure Points where
  /-- `shplonk_q`. -/
  q : Point
  /-- `kzg_quotient`. -/
  kzg : Point
  /-- The 28 key commitments, in key order. -/
  vk : ℕ → Point
  /-- `w1, w2, w3, w4, z_perm, lookup_inverses, lookup_read_counts, lookup_read_tags`. -/
  wit : ℕ → Point
  /-- `gemini_fold_comms`, 24 entries. -/
  fold : ℕ → Point
  /-- `gemini_masking_poly`; used only when `zk`. -/
  mask : Point
  /-- `libra_commitments`, 3 entries; used only when `zk`. -/
  libra : ℕ → Point

/-- The point at infinity, as 64 zero bytes. -/
def zeroPoint : Point := Array.repeat 64#usize 0#u8

/-- develop `G1Point::generator`: `x = 1`, `y = 2`. -/
def genPoint : Point := ((Array.repeat 64#usize 0#u8).set 31#usize 1#u8).set 63#usize 2#u8

variable (s : Scalars)

/-- `NUM_MASKING_POLYNOMIALS` for a ZK proof, else 0. -/
def mask : ℕ := if s.zk then 1 else 0

/-- `number_unshifted`: 36, plus the masking polynomial for a ZK proof. -/
def U : ℕ := 36 + mask s

/-- The first slot of the shifted entities, `1 + masking + WL`. -/
def S : ℕ := 1 + mask s + 28

/-- `msm_size`. -/
def msmSize : ℕ := if s.zk then 37 + s.n + 3 + 2 else 36 + s.n + 2

/-- The slot of the generator: `unshifted + log_n`, plus the three Libra slots for ZK. -/
def B : ℕ := U s + s.n + (if s.zk then 3 else 0)

/-- `fold_end`, the first slot after the fold denominators: `3 log_n + 1`. -/
def foldEnd : ℕ := 3 * s.n + 1

/-- The count of inverted denominators: `fold_end`, plus two for ZK. -/
def batchSize : ℕ := foldEnd s + (if s.zk then 2 else 0)

/-- `compute_squares`: `R^(2^i)`. -/
def sq (i : ℕ) : F := s.R ^ (2 ^ i)

/-- Denominator `i` of `batch_opening_claim`, for `i < batchSize`: `z - R`, `z + R`, `R`, the
fold denominators `sq i (1 - u i) + u i`, the pairs `z - sq (j+1)`, `z + sq (j+1)`, and for ZK
`z - g R` and `z - 1`. -/
def den (i : ℕ) : F :=
  if i = 0 then s.z - sq s 0
  else if i = 1 then s.z + sq s 0
  else if i = 2 then s.R
  else if i < 3 + s.n then sq s (i - 3) * (1 - s.u (i - 3)) + s.u (i - 3)
  else if i < foldEnd s then
    (if (i - (3 + s.n)) % 2 = 0 then s.z - sq s ((i - (3 + s.n)) / 2 + 1)
     else s.z + sq s ((i - (3 + s.n)) / 2 + 1))
  else if i = foldEnd s then s.z - Consistency.g * s.R
  else s.z - 1

/-- The inverse of denominator `i`. -/
noncomputable def di (i : ℕ) : F := (den s i)⁻¹

/-- `unshifted_scalar`: `1/d0 + nu/d1`. -/
noncomputable def us : F := di s 0 + s.nu * di s 1

/-- `shifted_scalar`: `(1/d2) (1/d0 - nu/d1)`. -/
noncomputable def ss : F := di s 2 * (di s 0 - s.nu * di s 1)

/-- Unshifted evaluation `k`: the masking evaluation first for ZK, then `sumcheck_evaluations`. -/
def ue (k : ℕ) : F := if s.zk then (if k = 0 then s.me else s.e (k - 1)) else s.e k

/-- `batched_evaluation` after the unshifted and the shifted loops. -/
def batched : F :=
  (∑ k ∈ Finset.range (U s), ue s k * s.rho ^ k) +
    ∑ k ∈ Finset.range 5, s.e (36 + k) * s.rho ^ (U s + k)

/-- `compute_fold_pos_evaluations`: the accumulator after the round of index `i`, for
`i < log_n`; `batched` from `log_n` on. -/
noncomputable def acc (i : ℕ) : F :=
  if h : i < s.n then
    (sq s i * acc (i + 1) * 2 - s.a i * (sq s i * (1 - s.u i) - s.u i)) * di s (3 + i)
  else batched s
termination_by s.n - i

/-- The constant term before the fold loop. -/
noncomputable def ct0 : F := acc s 0 * di s 0 + s.a 0 * s.nu * di s 1

/-- `scaling_factor_pos` of fold round `i`. -/
noncomputable def sfPos (i : ℕ) : F := s.nu ^ (2 * i + 2) * di s (3 + s.n + 2 * i)

/-- `scaling_factor_neg` of fold round `i`. -/
noncomputable def sfNeg (i : ℕ) : F := s.nu ^ (2 * i + 2) * s.nu * di s (3 + s.n + 2 * i + 1)

/-- The scalar of fold commitment `i`. -/
noncomputable def foldScalar (i : ℕ) : F := -sfNeg s i + -sfPos s i

/-- The constant term after the fold loop. -/
noncomputable def ctFold : F :=
  ct0 s + ∑ i ∈ Finset.range (s.n - 1),
    (sfNeg s i * s.a (i + 1) + sfPos s i * acc s (i + 1))

/-- The inverted denominator of Libra opening claim `j < 5`. -/
noncomputable def libraDen (j : ℕ) : F :=
  if j = 1 then di s (foldEnd s) else if j = 3 then di s (foldEnd s + 1) else di s 0

/-- `scaling_factor` of Libra opening claim `j < 5`. -/
noncomputable def sfLibra (j : ℕ) : F := libraDen s j * s.nu ^ (2 * s.n + j)

/-- The constant term after the Libra claims; claim 3 has no evaluation. -/
noncomputable def ctZk : F :=
  ctFold s + sfLibra s 0 * s.L 0 + sfLibra s 1 * s.L 1 + sfLibra s 2 * s.L 2 +
    sfLibra s 4 * s.L 3

/-- The scalar of the generator slot. -/
noncomputable def ct : F := if s.zk then ctZk s else ctFold s

/-- The scalar of MSM slot `i < msmSize`, as develop writes it. -/
noncomputable def scalar (i : ℕ) : F :=
  if i = 0 then 1
  else if i ≤ U s then
    (if S s ≤ i ∧ i < S s + 5 then -us s * s.rho ^ (i - 1) + -ss s * s.rho ^ (U s + (i - S s))
     else -us s * s.rho ^ (i - 1))
  else if i < U s + s.n then foldScalar s (i - (U s + 1))
  else if s.zk ∧ i = U s + s.n then -sfLibra s 0
  else if s.zk ∧ i = U s + s.n + 1 then -sfLibra s 1 + -sfLibra s 2 + -sfLibra s 3
  else if s.zk ∧ i = U s + s.n + 2 then -sfLibra s 4
  else if i = B s then ct s
  else if i = B s + 1 then s.z
  else 0

/-- The point of MSM slot `i < msmSize`, as develop writes it. -/
def point (p : Points) (i : ℕ) : Point :=
  if i = 0 then p.q
  else if s.zk ∧ i = 1 then p.mask
  else if i < S s then p.vk (i - (1 + mask s))
  else if i ≤ U s then p.wit (i - S s)
  else if i < U s + s.n then p.fold (i - (U s + 1))
  else if s.zk ∧ i < U s + s.n + 3 then p.libra (i - (U s + s.n))
  else if i = B s then genPoint
  else if i = B s + 1 then p.kzg
  else zeroPoint

/-- The MSM terms `(point, scalar)` of slots `0 .. msmSize`. -/
noncomputable def terms (p : Points) : List (Point × F) :=
  (List.range (msmSize s)).map fun i => (point s p i, scalar s i)

/-- The terms that `g1_msm` sends to the host: those with a non-zero scalar. -/
noncomputable def msmTerms (p : Points) : List (Point × F) :=
  (terms s p).filter fun t => decide (t.2 ≠ 0)

/-- develop's `batch_opening_claim`: `ShpleminiFailed` for `log_n` outside `1..=25` or a zero
denominator, the consistency outcome for ZK, else the MSM terms. -/
noncomputable def claim (p : Points) : Except reference_error.VerifyError (List (Point × F)) :=
  if s.n = 0 ∨ 25 < s.n then .error .ShpleminiFailed
  else if ∃ i < batchSize s, den s i = 0 then .error .ShpleminiFailed
  else if s.zk then
    match Consistency.refOutcome s.L s.R s.u s.le s.n with
    | .Accept => .ok (terms s p)
    | .GeminiChallengeInSubgroup => .error .GeminiChallengeInSubgroup
    | .ConsistencyCheckFailed => .error .ConsistencyCheckFailed
  else .ok (terms s p)

/-- The stage outcome: the error of `claim`, or the terms with a non-zero scalar. -/
noncomputable def run (p : Points) : Except reference_error.VerifyError (List (Point × F)) :=
  (claim s p).map fun ts => ts.filter fun t => decide (t.2 ≠ 0)

/-- Word `k` of a number below `2^256`, least significant first. -/
def w64 (x : ℕ) (k : ℕ) : U64 :=
  U64.ofNatCore (x / 2 ^ (64 * k) % 2 ^ 64) (by
    have := Nat.mod_lt (x / 2 ^ (64 * k)) (show 0 < 2 ^ 64 by norm_num)
    simpa [UScalarTy.numBits] using this)

/-- The words that the host takes for a scalar: its canonical value, least significant first. -/
def wordsOf (x : F) : Array U64 4#usize :=
  Array.make 4#usize [w64 x.val 0, w64 x.val 1, w64 x.val 2, w64 x.val 3]

/-! ### Facts for the algebra -/

/-- Fold denominator `i < log_n`. -/
theorem den_fold (i : ℕ) (hi : i < s.n) :
    den s (3 + i) = sq s i * (1 - s.u i) + s.u i := by
  unfold den
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-- The first denominator of pair `i`, for `i + 1 < log_n`. -/
theorem den_pos (i : ℕ) (hi : i + 1 < s.n) :
    den s (3 + s.n + 2 * i) = s.z - sq s (i + 1) := by
  unfold den foldEnd
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega),
    show (3 + s.n + 2 * i - (3 + s.n)) / 2 = i by omega]

/-- The second denominator of pair `i`, for `i + 1 < log_n`. -/
theorem den_neg (i : ℕ) (hi : i + 1 < s.n) :
    den s (3 + s.n + 2 * i + 1) = s.z + sq s (i + 1) := by
  unfold den foldEnd
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega),
    show (3 + s.n + 2 * i + 1 - (3 + s.n)) / 2 = i by omega]

/-- The ZK denominator `z - g R`, for `log_n ≥ 1`. -/
theorem den_fe (h1 : 1 ≤ s.n) : den s (foldEnd s) = s.z - Consistency.g * s.R := by
  unfold den
  rw [ite_eq_right (by unfold foldEnd; omega), ite_eq_right (by unfold foldEnd; omega),
    ite_eq_right (by unfold foldEnd; omega), ite_eq_right (by unfold foldEnd; omega),
    ite_eq_right (by omega), ite_eq_left rfl]

/-- The ZK denominator `z - 1`, for `log_n ≥ 1`. -/
theorem den_fe1 (h1 : 1 ≤ s.n) : den s (foldEnd s + 1) = s.z - 1 := by
  unfold den
  rw [ite_eq_right (by unfold foldEnd; omega), ite_eq_right (by unfold foldEnd; omega),
    ite_eq_right (by unfold foldEnd; omega), ite_eq_right (by unfold foldEnd; omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The fold accumulator of round `i < log_n`. -/
theorem acc_lt (i : ℕ) (hi : i < s.n) : acc s i =
    (sq s i * acc s (i + 1) * 2 - s.a i * (sq s i * (1 - s.u i) - s.u i)) * di s (3 + i) := by
  rw [acc, dite_eq_left hi]

/-- The fold accumulator from `log_n` on is `batched`. -/
theorem acc_ge (i : ℕ) (hi : s.n ≤ i) : acc s i = batched s := by
  rw [acc, dite_eq_right (by omega)]

/-! ### The slots of the MSM -/

theorem mask_le : mask s ≤ 1 := by unfold mask; split <;> omega

theorem msmSize_eq : msmSize s = B s + 2 := by
  unfold msmSize B U mask; cases s.zk <;> simp

theorem B_false (hz : s.zk = false) : B s = U s + s.n := by simp [B, hz]

theorem B_true (hz : s.zk = true) : B s = U s + s.n + 3 := by simp [B, hz]

/-- Slot 0 holds `shplonk_q` with scalar 1. -/
theorem scalar_zero : scalar s 0 = 1 := by simp [scalar]

/-- An unshifted slot `1 ≤ i ≤ unshifted`, with the shifted part in slots `S .. S + 5`. -/
theorem scalar_low (i : ℕ) (h1 : 1 ≤ i) (h : i ≤ U s) : scalar s i =
    if S s ≤ i ∧ i < S s + 5 then -us s * s.rho ^ (i - 1) + -ss s * s.rho ^ (U s + (i - S s))
    else -us s * s.rho ^ (i - 1) := by
  rw [scalar, ite_eq_right (by omega), ite_eq_left h]

/-- The slot of fold commitment `i`, for `i + 1 < log_n`. -/
theorem scalar_fold (i : ℕ) (h : i + 1 < s.n) : scalar s (U s + 1 + i) = foldScalar s i := by
  rw [scalar, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show U s + 1 + i - (U s + 1) = i by omega]

theorem scalar_lib0 (hzk : s.zk = true) (h1 : 1 ≤ s.n) :
    scalar s (U s + s.n) = -sfLibra s 0 := by
  rw [scalar, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hzk, rfl⟩]

theorem scalar_lib1 (hzk : s.zk = true) (h1 : 1 ≤ s.n) :
    scalar s (U s + s.n + 1) = -sfLibra s 1 + -sfLibra s 2 + -sfLibra s 3 := by
  rw [scalar, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by rintro ⟨-, h⟩; omega), ite_eq_left ⟨hzk, rfl⟩]

theorem scalar_lib2 (hzk : s.zk = true) (h1 : 1 ≤ s.n) :
    scalar s (U s + s.n + 2) = -sfLibra s 4 := by
  rw [scalar, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by rintro ⟨-, h⟩; omega), ite_eq_right (by rintro ⟨-, h⟩; omega),
    ite_eq_left ⟨hzk, rfl⟩]

/-- The generator slot holds the constant term. -/
theorem scalar_B (h1 : 1 ≤ s.n) : scalar s (B s) = ct s := by
  cases hz : s.zk
  · rw [B_false s hz, scalar, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h),
      ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h),
      ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h),
      ← B_false s hz, ite_eq_left rfl]
  · rw [B_true s hz, scalar, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, h⟩; omega),
      ite_eq_right (by rintro ⟨-, h⟩; omega), ite_eq_right (by rintro ⟨-, h⟩; omega),
      ← B_true s hz, ite_eq_left rfl]

/-- The last slot holds `shplonk_z`. -/
theorem scalar_B1 (h1 : 1 ≤ s.n) : scalar s (B s + 1) = s.z := by
  cases hz : s.zk
  · rw [B_false s hz, scalar, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h),
      ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h),
      ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h),
      ← B_false s hz, ite_eq_right (by omega), ite_eq_left rfl]
  · rw [B_true s hz, scalar, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, h⟩; omega),
      ite_eq_right (by rintro ⟨-, h⟩; omega), ite_eq_right (by rintro ⟨-, h⟩; omega),
      ← B_true s hz, ite_eq_right (by omega), ite_eq_left rfl]

section points

variable (p : Points)

theorem point_zero : point s p 0 = p.q := by simp [point]

theorem point_mask (hzk : s.zk = true) : point s p 1 = p.mask := by
  rw [point, ite_eq_right (by omega), ite_eq_left ⟨hzk, rfl⟩]

/-- Key commitment `i < 28` sits at `1 + masking + i`. -/
theorem point_vk (i : ℕ) (h : i < 28) : point s p (1 + mask s + i) = p.vk i := by
  rw [point, ite_eq_right (by omega), ite_eq_right ?_, ite_eq_left (by unfold S; omega),
    show 1 + mask s + i - (1 + mask s) = i by omega]
  rintro ⟨hz, e⟩
  unfold mask at e
  simp only [hz, ↓reduceIte] at e
  omega

/-- Witness commitment `j < 8` sits at `S + j`. -/
theorem point_wit (j : ℕ) (h : j < 8) : point s p (S s + j) = p.wit j := by
  have hm := mask_le s
  rw [point, ite_eq_right (by unfold S; omega),
    ite_eq_right (by rintro ⟨-, e⟩; unfold S at e; omega),
    ite_eq_right (by omega), ite_eq_left (by unfold S U; omega), Nat.add_sub_cancel_left]

/-- Fold commitment `i` sits at `unshifted + 1 + i`, for `i + 1 < log_n`. -/
theorem point_fold (i : ℕ) (h : i + 1 < s.n) : point s p (U s + 1 + i) = p.fold i := by
  have hm := mask_le s
  rw [point, ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, e⟩; unfold U at e; omega),
    ite_eq_right (by unfold S U; omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show U s + 1 + i - (U s + 1) = i by omega]

/-- Libra commitment `j < 3` sits at `unshifted + log_n + j`, for ZK. -/
theorem point_libra (hzk : s.zk = true) (h1 : 1 ≤ s.n) (j : ℕ) (h : j < 3) :
    point s p (U s + s.n + j) = p.libra j := by
  have hm := mask_le s
  have hU : U s = 36 + mask s := rfl
  rw [point, ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, e⟩; omega),
    ite_eq_right (by unfold S; omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left ⟨hzk, by omega⟩, show U s + s.n + j - (U s + s.n) = j by omega]

theorem point_B (h1 : 1 ≤ s.n) : point s p (B s) = genPoint := by
  have hm := mask_le s
  have hU : U s = 36 + mask s := rfl
  cases hz : s.zk
  · rw [B_false s hz, point, ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, e⟩; omega),
      ite_eq_right (by unfold S; omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h), ← B_false s hz, ite_eq_left rfl]
  · rw [B_true s hz, point, ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, e⟩; omega),
      ite_eq_right (by unfold S; omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rintro ⟨-, e⟩; omega), ← B_true s hz, ite_eq_left rfl]

theorem point_B1 (h1 : 1 ≤ s.n) : point s p (B s + 1) = p.kzg := by
  have hm := mask_le s
  have hU : U s = 36 + mask s := rfl
  cases hz : s.zk
  · rw [B_false s hz, point, ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, e⟩; omega),
      ite_eq_right (by unfold S; omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rintro ⟨h, -⟩; rw [hz] at h; cases h), ← B_false s hz,
      ite_eq_right (by omega),
      ite_eq_left rfl]
  · rw [B_true s hz, point, ite_eq_right (by omega), ite_eq_right (by rintro ⟨-, e⟩; omega),
      ite_eq_right (by unfold S; omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by rintro ⟨-, e⟩; omega), ← B_true s hz, ite_eq_right (by omega),
      ite_eq_left rfl]

end points

theorem msmSize_pos : 0 < msmSize s := by unfold msmSize; split <;> omega

/-- The first term is `(shplonk_q, 1)`. -/
theorem terms_head (p : Points) : (terms s p).head? = some (p.q, 1) := by
  unfold terms
  obtain ⟨m, hm⟩ : ∃ m, msmSize s = m + 1 :=
    ⟨msmSize s - 1, by have := msmSize_pos s; omega⟩
  rw [hm, List.range_succ_eq_map]
  simp [point, scalar]

/-- The filtered terms start with `(shplonk_q, 1)`, so they are never empty. -/
theorem msmTerms_head (p : Points) : (msmTerms s p).head? = some (p.q, 1) := by
  unfold msmTerms terms
  obtain ⟨m, hm⟩ : ∃ m, msmSize s = m + 1 :=
    ⟨msmSize s - 1, by have := msmSize_pos s; omega⟩
  rw [hm, List.range_succ_eq_map]
  simp [point, scalar]

theorem msmTerms_ne_nil (p : Points) : msmTerms s p ≠ [] := by
  intro h
  have := msmTerms_head s p
  rw [h] at this
  simp at this

/-- A successful `claim` gives `terms`. -/
theorem claim_ok (p : Points) (ts : List (Point × F)) (h : claim s p = .ok ts) :
    ts = terms s p := by
  unfold claim at h
  split_ifs at h
  · split at h <;> first | (cases h; rfl) | cases h
  · cases h; rfl

/-- A successful `run` gives `msmTerms`, which is never empty. -/
theorem run_ok (p : Points) (ts : List (Point × F)) (h : run s p = .ok ts) :
    ts = msmTerms s p ∧ ts ≠ [] := by
  unfold run at h
  cases hc : claim s p with
  | error e => rw [hc] at h; cases h
  | ok xs =>
    rw [hc] at h
    cases h
    rw [claim_ok s p xs hc]
    exact ⟨rfl, msmTerms_ne_nil s p⟩

end Shplemini
