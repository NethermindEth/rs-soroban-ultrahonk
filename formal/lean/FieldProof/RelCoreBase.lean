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

@[step] theorem mul_ff_so (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared0Fr.Insts.CoreOpsArithMulFrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithMulFrFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) (fac6_of_lz (lz_of_valid hb.1)) ha.2 hb.2
    as ⟨c, hc⟩
  exact hc

/-- `mont::add` of reduced values. -/
theorem km_add (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.mont.add a b ⦃ c => FV c (x + y) ⦄ := by
  step with _root_.add_spec a b ha.1 hb.1 as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold fv; rw [e', ← ha.2, ← hb.2]; unfold fv; ring

/-- `mont::sub` of reduced values. -/
theorem km_sub (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.mont.sub a b ⦃ c => FV c (x - y) ⦄ := by
  step with _root_.sub_spec a b ha.1 hb.1 as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  rw [← ha.2, ← hb.2]; unfold fv; rw [← e']; ring

@[step] theorem add_oo (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithAddFrFr.add a b ⦃ c => FV c (x + y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithAddFrFr.add
  step with km_add a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem add_os (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithAddShared0FrFr.add a b ⦃ c => FV c (x + y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithAddShared0FrFr.add
  step with km_add a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem add_so (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared0Fr.Insts.CoreOpsArithAddFrFr.add a b ⦃ c => FV c (x + y) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithAddFrFr.add
  step with km_add a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem add_ss (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared1Fr.Insts.CoreOpsArithAddShared0FrFr.add a b ⦃ c => FV c (x + y) ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithAddShared0FrFr.add
  step with km_add a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem sub_so (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared0Fr.Insts.CoreOpsArithSubFrFr.sub a b ⦃ c => FV c (x - y) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithSubFrFr.sub
  step with km_sub a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem sub_ss (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared1Fr.Insts.CoreOpsArithSubShared0FrFr.sub a b ⦃ c => FV c (x - y) ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithSubShared0FrFr.sub
  step with km_sub a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem clone_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone a ⦃ c => FV c x ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU32 a (by simp) as ⟨c, hc⟩
  rw [← hc]; exact ha

theorem one_v : FV ultrahonk_core.field.Fr.ONE 1 := one_spec

end Rel.Core
