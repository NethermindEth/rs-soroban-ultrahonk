import FieldProof.SumcheckCore
import FieldProof.SumcheckConst
import FieldProof.ClaimsSop
import FieldProof.ClaimsPow
import FieldProof.RelDefs
/-! Field specs of the `Fr`, `Sum` and `Difference` operations that `ultrahonk_core::relations`
uses. Each spec carries the field value as a ghost argument, so `step*` builds the value of a
whole function. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel.Core
open Sumcheck Sumcheck.Round

/-- A reduced `Fr` holding `x`. -/
def FV (a : A9) (x : F) : Prop := Valid a ∧ fv a = x

/-- A `Sum` holding `x`. -/
def SV (a : A9) (x : F) : Prop := Lz a ∧ fv a = x

/-- A `Difference` holding `x`. -/
def DV (a : A9) (x : F) : Prop := Fac 6 a ∧ fv a = x

/-- `mont_mul` of a sum operand and a factor of bound 6. -/
theorem mm_lz (a b : A9) (x y : F) (ha : Lz a) (hb : Fac 6 b) (ex : fv a = x) (ey : fv b = y) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => FV c (x * y) ⦄ :=
  spec_mono (mul_lz a b ha hb) fun c ⟨hc, e⟩ => ⟨hc, by rw [fv_of_pv e, ex, ey]⟩

/-- `mont_mul` of a difference and a sum operand. -/
theorem mm_dl (a b : A9) (x y : F) (ha : Fac 6 a) (hb : Lz b) (ex : fv a = x) (ey : fv b = y) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => FV c (x * y) ⦄ := by
  have hab : value a * value b ≤ 24 * r^2 := by
    have := Nat.mul_le_mul ha.2 hb.2.le
    have : 6 * r * (4 * r) = 24 * r^2 := by ring
    omega
  apply spec_mono (Products.mont_mul_diff_sum a b ha.1 hb.1 hab)
  rintro c ⟨hc, e⟩
  refine ⟨hc, ?_⟩
  unfold fv at *
  rw [cast_mont e, ← ex, ← ey]; push_cast; ring

@[step] theorem mul_ff_ss (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) (fac6_of_lz (lz_of_valid hb.1)) ha.2 hb.2
    as ⟨c, hc⟩
  exact hc

@[step] theorem mul_ff_os (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0FrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0FrFr.mul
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

@[step] theorem mul_ff_oo (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithMulFrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithMulFrFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) (fac6_of_lz (lz_of_valid hb.1)) ha.2 hb.2
    as ⟨c, hc⟩
  exact hc

/-- `&Fr * Difference`. -/
@[step] theorem mul_fd_s (a b : A9) (x y : F) (ha : FV a x) (hb : DV b y) :
    Shared0Fr.Insts.CoreOpsArithMulDifferenceFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithMulDifferenceFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) hb.1 ha.2 hb.2 as ⟨c, hc⟩
  exact hc

/-- `Fr * Difference`. -/
@[step] theorem mul_fd_o (a b : A9) (x y : F) (ha : FV a x) (hb : DV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithMulDifferenceFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithMulDifferenceFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) hb.1 ha.2 hb.2 as ⟨c, hc⟩
  exact hc

/-- `Difference * Fr`. -/
@[step] theorem mul_df (a b : A9) (x y : F) (ha : DV a x) (hb : FV b y) :
    ultrahonk_core.field.Difference.Insts.CoreOpsArithMulFrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Difference.Insts.CoreOpsArithMulFrFr.mul
  step with mm_dl a b x y ha.1 (lz_of_valid hb.1) ha.2 hb.2 as ⟨c, hc⟩
  exact hc

/-- `&Fr * Sum`. -/
@[step] theorem mul_fs_s (a b : A9) (x y : F) (ha : FV a x) (hb : SV b y) :
    Shared0Fr.Insts.CoreOpsArithMulSumFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithMulSumFr.mul
  step with mm_lz a b x y (lz_of_valid ha.1) (fac6_of_lz hb.1) ha.2 hb.2 as ⟨c, hc⟩
  exact hc

/-- `Sum * Sum`. -/
@[step] theorem mul_ss' (a b : A9) (x y : F) (ha : SV a x) (hb : SV b y) :
    ultrahonk_core.field.Sum.Insts.CoreOpsArithMulSumFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Sum.Insts.CoreOpsArithMulSumFr.mul
  step with mm_lz a b x y ha.1 (fac6_of_lz hb.1) ha.2 hb.2 as ⟨c, hc⟩
  exact hc

/-- `Sum * Fr`. -/
@[step] theorem mul_sf (a b : A9) (x y : F) (ha : SV a x) (hb : FV b y) :
    ultrahonk_core.field.Sum.Insts.CoreOpsArithMulFrFr.mul a b
      ⦃ c => FV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Sum.Insts.CoreOpsArithMulFrFr.mul
  step with mm_lz a b x y ha.1 (fac6_of_lz (lz_of_valid hb.1)) ha.2 hb.2 as ⟨c, hc⟩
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

@[step] theorem sub_oo (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithSubFrFr.sub a b ⦃ c => FV c (x - y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithSubFrFr.sub
  step with km_sub a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem sub_os (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithSubShared0FrFr.sub a b ⦃ c => FV c (x - y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithSubShared0FrFr.sub
  step with km_sub a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem sub_so (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared0Fr.Insts.CoreOpsArithSubFrFr.sub a b ⦃ c => FV c (x - y) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithSubFrFr.sub
  step with km_sub a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem sub_ss (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    Shared1Fr.Insts.CoreOpsArithSubShared0FrFr.sub a b ⦃ c => FV c (x - y) ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithSubShared0FrFr.sub
  step with km_sub a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem add_lazy_v (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.add_lazy a b ⦃ s => SV s (x + y) ⦄ :=
  spec_mono (fr_add_lazy a b ha.1 hb.1) fun s ⟨h1, h2, e⟩ =>
    ⟨⟨h1, h2⟩, by rw [e, ha.2, hb.2]⟩

@[step] theorem sub_lazy_v (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.sub_lazy a b ⦃ d => DV d (x - y) ⦄ :=
  spec_mono (fr_sub_lazy a b ha.1 hb.1) fun d ⟨h1, e⟩ => ⟨h1, by rw [e, ha.2, hb.2]⟩

@[step] theorem square_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.square a ⦃ c => FV c (x * x) ⦄ :=
  spec_mono (sqr_f a ha.1) fun c ⟨hc, e⟩ => ⟨hc, by rw [e, ha.2]⟩

@[step] theorem clone_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone a ⦃ c => FV c x ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU32 a (by simp) as ⟨c, hc⟩
  rw [← hc]; exact ha

theorem one_v : FV ultrahonk_core.field.Fr.ONE 1 := one_spec

@[step] theorem pow_v (a : A9) (x : F) (exp : U64) (ha : FV a x) :
    ultrahonk_core.field.Fr.pow a exp ⦃ c => FV c (x ^ exp.val) ⦄ := by
  unfold ultrahonk_core.field.Fr.pow
  step with Claims.mont_pow_spec a exp ha.1 as ⟨c, hc, hP⟩
  refine ⟨hc, ?_⟩
  unfold Claims.Pow at hP
  rw [← ha.2]; unfold fv
  have hu : (2 : F) ^ 261 ≠ 0 := rm_ne
  have hP' : (value c : F) * (2 ^ 261) ^ exp.val = (value a : F) ^ exp.val * 2 ^ 261 := by
    rw [← pow_mul]; exact hP
  have hue : ((2 : F) ^ 261) ^ exp.val ≠ 0 := pow_ne_zero _ hu
  rw [mul_pow, inv_pow, show Rm = (2 : F) ^ 261 from rfl, eq_mul_inv_iff_mul_eq₀ hue,
    mul_right_comm, hP', mul_assoc, mul_inv_cancel₀ hu, mul_one]

end Rel.Core
