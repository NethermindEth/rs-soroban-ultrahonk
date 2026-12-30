import FieldProof.SumcheckCore
import FieldProof.SumcheckConst
import FieldProof.ClaimsBase
import FieldProof.SumcheckDefs
/-! Field specs of the `Fr`, `Sum` and `Difference` operations that `ultrahonk_core::relations`
uses. Each spec carries the field value as a ghost argument, so `step*` builds the value of a
whole function. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel.Core
open Sumcheck Sumcheck.Round

/-- A reduced `Fr` holding `x`. -/
def FV (a : A9) (x : F) : Prop := Valid a ∧ fv a = x

/-- `mont_mul` of a sum operand and a factor of bound 6. -/
theorem mm_lz (a b : A9) (x y : F) (ha : Lz a) (hb : Fac 6 b) (ex : fv a = x) (ey : fv b = y) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => FV c (x * y) ⦄ :=
  spec_mono (mul_lz a b ha hb) fun c ⟨hc, e⟩ => ⟨hc, by rw [fv_of_pv e, ex, ey]⟩

@[step] theorem mul_ff_ss (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) (fac6_of_lz (lz_of_valid hb.1)) ha.2 hb.2
    as ⟨c, hc⟩
  exact hc

@[step] theorem clone_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone a ⦃ c => FV c x ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU32 a (by simp) as ⟨c, hc⟩
  rw [← hc]; exact ha

end Rel.Core
