import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
import FieldProof.SumcheckAlgebra
import FieldProof.SumcheckRef
import FieldProof.SumcheckConst
import FieldProof.SumcheckCore
/-! The next round target depends only on the values it reads. -/
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck
open Claims (U4)
/-- `naiveNext` reads `y` only below `N`. -/
theorem naiveNext_congr (N : ℕ) (y y' : ℕ → F) (u : F) (h : ∀ k < N, y k = y' k) :
    naiveNext N y u = naiveNext N y' u := by
  unfold naiveNext
  rw [Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]]

end Sumcheck

open Sumcheck
