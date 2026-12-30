module
public import Mathlib.Tactic
public import FieldProof.Extraction.Funs
/-! The number that an array of 64-bit words holds, least significant word first. -/
@[expose] public section
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof

/-- Word `k` of an array, as a number. -/
def W {n : Usize} (a : Array U64 n) (k : ℕ) : ℕ := (a.val[k]!).val
/-- Value of the first `m` words, base `2^64`. -/
def wN {n : Usize} (a : Array U64 n) (m : ℕ) : ℕ := ∑ k ∈ Finset.range m, W a k * 2^(64*k)
/-- The number that a crypto-bigint `U256` holds. -/
def u256 (x : crypto_bigint.uint.Uint 4#usize) : ℕ := wN x.limbs 4

theorem U64_lt (a : U64) : a.val < 2^64 := by scalar_tac

theorem W_lt {n : Usize} (a : Array U64 n) (k : ℕ) : W a k < 2^64 := U64_lt _

theorem wN_succ {n : Usize} (a : Array U64 n) (m : ℕ) :
    wN a (m+1) = wN a m + W a m * 2^(64*m) := by
  simp [wN, Finset.sum_range_succ]

theorem wN_four {n : Usize} (a : Array U64 n) :
    wN a 4 = W a 0 + W a 1 * 2^64 + W a 2 * 2^128 + W a 3 * 2^192 := by
  simp [wN, Finset.sum_range_succ]

theorem wN_lt {n : Usize} (a : Array U64 n) : wN a 4 < 2^256 := by
  have := W_lt a 0; have := W_lt a 1; have := W_lt a 2; have := W_lt a 3
  rw [wN_four]; omega

theorem wN_congr {n m : Usize} (a : Array U64 n) (b : Array U64 m) (k : ℕ)
    (h : ∀ j < k, W a j = W b j) : wN a k = wN b k := by
  unfold wN
  exact Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]

/-- Two four-word arrays that hold the same number are equal. -/
theorem eq_of_wN (a b : Array U64 4#usize) (h : wN a 4 = wN b 4) : a = b := by
  have := W_lt a 0; have := W_lt a 1; have := W_lt a 2; have := W_lt a 3
  have := W_lt b 0; have := W_lt b 1; have := W_lt b 2; have := W_lt b 3
  rw [wN_four, wN_four] at h
  have hw : ∀ k < 4, W a k = W b k := by intro k hk; interval_cases k <;> omega
  apply (Array.eq_iff a b).mpr
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have e := hw k (by simpa using h1)
  unfold W at e
  rw [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at e
  exact UScalar.eq_of_val_eq e

theorem W_get {n : Usize} (a : Array U64 n) (i : ℕ) (h : i < a.val.length) :
    (a.val[i]).val = W a i := by
  unfold W; rw [getElem!_pos a.val i h]

theorem W_set_ne {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (k : ℕ) (h : k ≠ i.val) :
    W (a.set i x) k = W a k := by
  unfold W
  have := Array.getElem!_Nat_set_ne a i k x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  rw [this]

theorem W_set_eq {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (h : i.val < n.val) :
    W (a.set i x) i.val = x.val := by
  unfold W; simp [h]

/-- Writing word `i` leaves the value of the words below `i` unchanged. -/
theorem wN_set {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) :
    wN (a.set i x) i.val = wN a i.val :=
  wN_congr _ _ _ fun j hj => W_set_ne _ _ _ _ (by omega)

theorem W_repeat {n : Usize} (x : U64) (k : ℕ) (h : k < n.val) :
    W (Array.repeat n x) k = x.val := by
  unfold W; simp [h]

/-- The next word of an array that a loop fills upwards. -/
theorem W_fill {n : Usize} (a : Array U64 n) (i : Usize) (x : U64) (f : ℕ → ℕ)
    (hi : i.val < n.val) (h : ∀ k < i.val, W a k = f k) (hx : x.val = f i.val) :
    ∀ k < i.val + 1, W (a.set i x) k = f k := by
  intro k hk
  by_cases e : k = i.val
  · subst e; rw [W_set_eq _ _ _ hi, hx]
  · rw [W_set_ne _ _ _ _ e]; exact h k (by omega)
