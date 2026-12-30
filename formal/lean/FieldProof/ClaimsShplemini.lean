import FieldProof.ShpleminiCoreInv
import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
import FieldProof.SumcheckDefs
import FieldProof.Mathlib
import FieldProof.SumcheckRef
import FieldProof.ConsistencyCoreOps
import FieldProof.SumcheckConst
import FieldProof.ShpleminiRefMain
/-! The Shplemini stage: the core and develop make the same host calls and return the same result,
for every input and host answer. The core's inverse hint is checked, so a wrong one rejects. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Sumcheck (F)
open Core (HI hint)

/-- The number that four little-endian words hold. -/
def wordsVal (w : Array U64 4#usize) : ℕ :=
  w.val[0]!.val + w.val[1]!.val * 2 ^ 64 + w.val[2]!.val * 2 ^ 128 + w.val[3]!.val * 2 ^ 192

theorem wordsVal_of (x : F) : wordsVal (wordsOf x) = x.val := by
  have hx : x.val < 2 ^ 256 := (ZMod.val_lt x).trans Library.r_lt
  have h : ∀ k, (w64 x.val k).val = x.val / 2 ^ (64 * k) % 2 ^ 64 := fun k => by unfold w64; rfl
  have e : wordsVal (wordsOf x) = (w64 x.val 0).val + (w64 x.val 1).val * 2 ^ 64 +
      (w64 x.val 2).val * 2 ^ 128 + (w64 x.val 3).val * 2 ^ 192 := by
    simp [wordsVal, wordsOf, Array.make]
  rw [e, h, h, h, h]
  norm_num at hx ⊢
  omega

/-- The hints `H`, requested after `m` others, all got a correct answer: each times its answer,
read modulo `r`, is 1. -/
def GoodHints (answers : host_log.Answers) (m : ℕ) (H : List (Array U64 4#usize)) : Prop :=
  ∀ (k : ℕ) (w : Array U64 4#usize), H[k]? = some w →
    (wordsVal w : F) * (Consistency.Core.beNum
      (answers.inverses.val.getD (m + k) (Array.repeat 32#usize 0#u8)) : F) = 1

theorem good_nil (a : host_log.Answers) (m : ℕ) : GoodHints a m [] := by
  intro k w h; simp at h

theorem good_one (log : HL) (x : F) :
    GoodHints log.answers log.hints.val.length [wordsOf x] ↔ x * hint log = 1 := by
  have e : (wordsVal (wordsOf x) : F) = x := by rw [wordsVal_of, ZMod.natCast_zmod_val]
  constructor
  · intro h
    have := h 0 _ rfl
    rwa [e] at this
  · intro h k w hw
    cases k with
    | zero => cases hw; rw [e]; exact h
    | succ k => simp at hw

end Shplemini
