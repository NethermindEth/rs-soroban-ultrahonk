import FieldProof.ClaimsSumcheck
/-! develop's sumcheck loop in the field, with the relation sum as an input. Both the core and
the reference compute these values. -/
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck

/-- One round: the round check `y 0 + y 1 = t`, the next target and the pow update. -/
def roundStep (N : ℕ) (y : ℕ → F) (u g : F) : Option (F × F) → Option (F × F)
  | none => none
  | some (t, p) =>
    if y 0 + y 1 = t then (naiveNext N y u).map fun t' => (t', powNext g p u) else none

/-- The round target and pow after `n` rounds from target `t0`; `none` once a round fails. -/
def roundsModel (N : ℕ) (Y : ℕ → ℕ → F) (U G : ℕ → F) (t0 : F) : ℕ → Option (F × F)
  | 0 => some (t0, 1)
  | n + 1 => roundStep N (Y n) (U n) (G n) (roundsModel N Y U G t0 n)

theorem roundsModel_none (N : ℕ) (Y : ℕ → ℕ → F) (U G : ℕ → F) (t0 : F) (n m : ℕ)
    (h : roundsModel N Y U G t0 n = none) (hm : n ≤ m) : roundsModel N Y U G t0 m = none := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hl | hl
    · simp only [roundsModel, ih (by omega), roundStep]
    · have : n = m + 1 := by omega
      subst this; exact h

/-- The model reads `Y i` below 9, and `U i` and `G i`, only for rounds `i < n`. -/
theorem roundsModel_congr (N : ℕ) (hN : N ≤ 9) (Y Y' : ℕ → ℕ → F) (U U' G G' : ℕ → F) (t0 : F)
    (n : ℕ) (h : ∀ i < n, (∀ k < 9, Y i k = Y' i k) ∧ U i = U' i ∧ G i = G' i) :
    roundsModel N Y U G t0 n = roundsModel N Y' U' G' t0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [roundsModel]
    rw [ih fun i hi => h i (by omega)]
    obtain ⟨hy, hu, hg⟩ := h n (by omega)
    rcases roundsModel N Y' U' G' t0 n with _ | ⟨t, p⟩
    · rfl
    · simp only [roundStep]
      rw [hy 0 (by omega), hy 1 (by omega), hu, hg,
        naiveNext_congr N (Y n) (Y' n) (U' n) fun k hk => hy k (by omega)]

/-- `(1 - U 2) (1 - U 3) ... (1 - U (n - 1))`. -/
def rdp (U : ℕ → F) (n : ℕ) : F := ∏ i ∈ Finset.Ico 2 n, (1 - U i)

theorem rdp_congr (U U' : ℕ → F) (n : ℕ) (h : ∀ i < n, U i = U' i) : rdp U n = rdp U' n :=
  Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_Ico.mp hi).2]

theorem rdp_succ (U : ℕ → F) (n : ℕ) (hn : 2 ≤ n) : rdp U (n + 1) = rdp U n * (1 - U n) :=
  Finset.prod_Ico_succ_top hn _

end Sumcheck
