import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
import FieldProof.ConsistencyRefMain
import FieldProof.ConsistencyCoreMain
import FieldProof.SumcheckConst
/-! The models of the ZK consistency check depend only on the entries they read. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency

open Claims (U4)
open Sumcheck (F fv)
open Sumcheck.Round (A9)
open Core (fr coreOutcome)

/-- `lam` reads `u` only below `n`. -/
theorem lam_congr (u u' : ℕ → F) (n i : ℕ) (h : ∀ k < n, u k = u' k) :
    lam u n i = lam u' n i := by
  unfold lam
  by_cases h0 : i = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases hi : i ≤ 9 * n
    · rw [ite_eq_left hi, ite_eq_left hi, h _ (by omega)]
    · rw [ite_eq_right hi, ite_eq_right hi]

/-- `naiveDiff` reads `e` only below `4` and `u` only below `n`. -/
theorem naiveDiff_congr (e e' u u' : ℕ → F) (x le : F) (n : ℕ) (he : ∀ k < 4, e k = e' k)
    (hu : ∀ k < n, u k = u' k) : naiveDiff e x u le n = naiveDiff e' x u' le n := by
  unfold naiveDiff
  rw [Finset.sum_congr rfl fun i _ => by rw [lam_congr u u' n i hu], he 0 (by omega),
    he 1 (by omega), he 2 (by omega), he 3 (by omega)]

end Consistency

open Consistency
