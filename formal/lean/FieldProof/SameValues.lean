import FieldProof.SumcheckConst
import FieldProof.TranscriptBytes
import FieldProof.TranscriptHostLog
import FieldProof.RelCoreOps
/-! Specs of the comparisons in `src/host_log.rs`: each returns `true` on equal values. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv)
open Rel.Core (FV)
open Claims (U4)

/-- `same_bytes` returns `true` on equal entries. -/
theorem same_bytes_true (a b : Slice U8) (h : a.val = b.val) :
    host_log.same_bytes a b ⦃ res => res = true ⦄ := by
  unfold host_log.same_bytes host_log.same_bytes_loop
  have hl : a.length = b.length := by
    show a.val.length = b.val.length; rw [h]
  dsimp only
  split
  · rename_i hne
    exfalso
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (by scalar_tac)
  apply loop.spec_decr_nat (measure := fun (i : Usize) => b.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ b.length)
  · intro i hi
    simp only [host_log.same_bytes_loop.body]
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have : x = y := by rw [hx, hy]; simp only [h]
      simp only [this, bne_self_eq_false, Bool.false_eq_true, ite_false]
      step as ⟨j, hj⟩
      constructor <;> scalar_tac
    · simp
  · simp

/-- A test that returns `true`, then `k`. -/
theorem then_true (m k : Result Bool) (hm : m ⦃ res => res = true ⦄) (hk : k ⦃ res => res = true ⦄) :
    (do let c ← m; if c then k else ok false) ⦃ res => res = true ⦄ := by
  apply spec_bind hm
  intro c hc
  subst hc
  exact hk

end Tx
