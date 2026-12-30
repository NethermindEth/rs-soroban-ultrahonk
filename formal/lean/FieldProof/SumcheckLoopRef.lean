import FieldProof.SumcheckLoopCore
/-! What the reference `verify_sumcheck` (develop's loop) computes, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Loop

open Claims (U4)

/-- The field values of the reference rows. -/
def Yr (rows : Array (Array U4 9#usize) 25#usize) : ℕ → ℕ → F :=
  fun i k => (u256 ((rows.val[i]!).val[k]!) : F)

/-- The field values of an array of reference numbers. -/
def Ur (c : Array U4 25#usize) : ℕ → F := fun i => (u256 (c.val[i]!) : F)

/-- Numbers below `r` are equal exactly when their field elements are. -/
theorem u256_eq_iff (x y : U4) (hx : u256 x < r) (hy : u256 y < r) :
    u256 x = u256 y ↔ (u256 x : F) = (u256 y : F) := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- `same` of numbers below `r` tests the field equation. -/
theorem same_F (x y : U4) (hx : u256 x < r) (hy : u256 y < r) :
    reference.same x y ⦃ b => (b = true ↔ (u256 x : F) = (u256 y : F)) ⦄ :=
  spec_mono (Library.same_spec x y) fun b hb => by rw [hb, u256_eq_iff x y hx hy]

/-- The reference `sum_matches` tests `y[0] + y[1] = target`. -/
theorem ref_sum_matches_spec (y : Array U4 9#usize) (t : U4)
    (hy : ∀ k < 9, u256 (y.val[k]!) < r) (ht : u256 t < r) :
    reference_sumcheck.sum_matches y t ⦃ b =>
      (b = true ↔ (u256 (y.val[0]!) : F) + u256 (y.val[1]!) = u256 t) ⦄ := by
  unfold reference_sumcheck.sum_matches
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  rw [← getElem!_pos] at e0 e1
  subst e0 e1
  step with add_mod_F _ _ (hy 0 (by norm_num)) (hy 1 (by norm_num)) as ⟨s, hs, es⟩
  apply spec_mono (same_F s t hs ht)
  intro b hb
  rw [hb, es]

/-- `first_eight` keeps the first eight entries. -/
theorem first_eight_spec (y : Array U4 9#usize) :
    reference_sumcheck.first_eight y ⦃ a => ∀ k < 8, a.val[k]! = y.val[k]! ⦄ := by
  unfold reference_sumcheck.first_eight
  step as ⟨a0, e0⟩; step as ⟨a1, e1⟩; step as ⟨a2, e2⟩; step as ⟨a3, e3⟩
  step as ⟨a4, e4⟩; step as ⟨a5, e5⟩; step as ⟨a6, e6⟩; step as ⟨a7, e7⟩
  rw [← getElem!_pos] at e0 e1 e2 e3 e4 e5 e6 e7
  intro k hk
  interval_cases k <;> simp_all [Array.make]

end Sumcheck.Loop
