import FieldProof.ConsistencyRefLoops
/-! The outcome of develop's consistency check, `reference_consistency::evals_consistency`, in the
field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency

open Claims (U4)
open Sumcheck (F mul_mod_F add_mod_F sub_mod_F one_F)

/-- What develop's check returns: acceptance, or its error. -/
inductive Outcome where
  | Accept
  | GeminiChallengeInSubgroup
  | ConsistencyCheckFailed

/-- develop's outcome, from the field values of its inputs. -/
noncomputable def refOutcome (e : ℕ → F) (x : F) (u : ℕ → F) (le : F) (n : ℕ) :
    Outcome :=
  if x ^ 256 - 1 = 0 then .GeminiChallengeInSubgroup
  else if naiveDiff e x u le n = 0 then .Accept else .ConsistencyCheckFailed

/-- Index `k < n` of an array gives entry `k`. -/
theorem index_eq {n : Usize} (a : Array U4 n) (k : ℕ) (y : U4) (hk : k < a.val.length)
    (hy : y = a.val[k]) : y = a.val[k]! := by
  rw [hy, getElem!_pos a.val k hk]

/-- The sum of `lam_i / d_i` that develop computes as a dot product. -/
theorem dot_eq (u : ℕ → F) (x : F) (n : ℕ) (L W : ℕ → F) (hL : ∀ i < 256, L i = lam u n i)
    (hW : ∀ i < 256, W i = (den x i)⁻¹) :
    ∑ i ∈ Finset.range 256, L i * W i = ∑ i ∈ Finset.range 256, lam u n i * (den x i)⁻¹ :=
  Finset.sum_congr rfl fun i hi => by
    have := Finset.mem_range.mp hi
    rw [hL i this, hW i this]

end Consistency
