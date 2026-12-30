import FieldProof.ConsistencyAlgebra
import FieldProof.SumcheckCore
import FieldProof.SumcheckConst
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
/-! The `Fr` operations and constants that `ultrahonk_core::consistency` uses, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency.Core

open Sumcheck (F fv pv Rm)
open Sumcheck.Round

/-- `Fr * &Fr`. -/
theorem mul_o (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0FrFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0FrFr.mul
  step with mul_lz a b (lz_of_valid ha) (fac6_of_lz (lz_of_valid hb)) as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `Fr * &Difference`. -/
theorem mul_od (a b : A9) (ha : Valid a) (hb : Fac 6 b) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0DifferenceFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithMulShared0DifferenceFr.mul
  step with mul_lz a b (lz_of_valid ha) hb as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `Fr - &Fr`. -/
theorem sub_o (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithSubShared0FrFr.sub a b ⦃ c =>
      Valid c ∧ fv c = fv a - fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithSubShared0FrFr.sub
  step with _root_.sub_spec a b ha hb as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold fv; rw [← e']; ring

/-- `Fr + &Fr`. -/
theorem add_o (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithAddShared0FrFr.add a b ⦃ c =>
      Valid c ∧ fv c = fv a + fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithAddShared0FrFr.add
  step with _root_.add_spec a b ha hb as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold fv; rw [e']; ring

/-- `Fr::pow`. -/
theorem pow_o (a : A9) (ha : Valid a) (e : U64) :
    ultrahonk_core.field.Fr.pow a e ⦃ c => Valid c ∧ fv c = fv a ^ e.val ⦄ := by
  unfold ultrahonk_core.field.Fr.pow
  step with Claims.mont_pow_spec a e ha as ⟨c, hc, hP⟩
  refine ⟨hc, ?_⟩
  have hP' : (value c : F) * Rm ^ e.val = (value a : F) ^ e.val * Rm := by
    unfold Rm; rw [← pow_mul]; exact hP
  have hR := rm_ne
  unfold fv
  rw [mul_pow, inv_pow]
  field_simp
  linear_combination hP'

/-- `Fr::mul_add` of `Fr` operands with a `Difference` and an `Fr` factor. -/
theorem mul_add_o (a b c d : A9) (ha : Valid a) (hb : Fac 6 b) (hc : Valid c) (hd : Valid d) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Difference.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ fv e = fv a * fv b + fv c * fv d ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add.default
  simp only [ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedWrap.wrap,
    ultrahonk_core.field.Difference.Insts.Ultrahonk_coreFieldSealedRepr.limbs]
  have hB : value a * value b + value c * value d ≤ 168 * r^2 := by
    have m1 := Nat.mul_le_mul ha.2.le hb.2
    have m2 := Nat.mul_le_mul hc.2.le hd.2.le
    have : 2 * r * (6 * r) + 2 * r * (2 * r) = 16 * r^2 := by ring
    omega
  step with mma_spec a b c d ha.1 hb.1 hc.1 (fac_of_valid hd).1 hB as ⟨e, he, ee⟩
  refine ⟨he, ?_⟩
  unfold fv
  unfold pv at ee
  rw [ee]
  unfold fv
  ring

/-- `Fr::ZERO` is reduced and holds zero. -/
theorem zero_o : Valid ultrahonk_core.field.Fr.ZERO ∧ fv ultrahonk_core.field.Fr.ZERO = 0 := by
  unfold ultrahonk_core.field.Fr.ZERO
  obtain ⟨hv, h0⟩ := Sumcheck.valid_ZERO
  refine ⟨hv, ?_⟩
  unfold fv; rw [h0]; simp

/-- `Fr::clone` returns its argument. -/
theorem clone_o (a : A9) :
    ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone a ⦃ c => c = a ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU32 a (fun x _ => rfl) as ⟨c, hc⟩
  exact hc.symm

/-- The big-endian number of 32 bytes. -/
def beNum (b : Array U8 32#usize) : ℕ :=
  Sumcheck.beWord b 0 + Sumcheck.beWord b 1 * 2^64 + Sumcheck.beWord b 2 * 2^128
    + Sumcheck.beWord b 3 * 2^192

/-- `Fr::from_be_array` of bytes that encode `H < r` holds `H`. -/
theorem from_be_array_o (b : Array U8 32#usize) (H : ℕ) (hH : beNum b = H) (hr : H < r) :
    ultrahonk_core.field.Fr.from_be_array b ⦃ c => Valid c ∧ fv c = H ⦄ := by
  unfold ultrahonk_core.field.Fr.from_be_array
  step with Sumcheck.from_be_bytes_spec b as ⟨l, hl, hv⟩
  have hlH : value l = H := by rw [hv, ← hH]; rfl
  step with is_canonical_spec l hl as ⟨c, hc⟩
  have : c = true := hc.mpr (by omega)
  subst this
  step with Claims.massert_ok True trivial
  step with Products.to_mont_spec l hl (by rw [hlH]; unfold r at hr; omega) as ⟨m, hm, hmm⟩
  exact ⟨hm, Sumcheck.fv_of_modEq m H (by rwa [hlH] at hmm)⟩

theorem gN_lt : gN < r := by unfold gN r; norm_num

/-- `GENERATOR` holds `g`. -/
theorem generator_o : ultrahonk_core.consistency.GENERATOR ⦃ c => Valid c ∧ fv c = g ⦄ := by
  unfold ultrahonk_core.consistency.GENERATOR ultrahonk_core.consistency.SUBGROUP_GENERATOR
  exact from_be_array_o _ gN (by decide) gN_lt

/-- `GENERATOR_INVERSE` holds `g^-1`. -/
theorem generator_inverse_o :
    ultrahonk_core.consistency.GENERATOR_INVERSE ⦃ c => Valid c ∧ fv c = gi ⦄ := by
  unfold ultrahonk_core.consistency.GENERATOR_INVERSE
    ultrahonk_core.consistency.SUBGROUP_GENERATOR_INVERSE
  exact from_be_array_o _ giN (by decide) (by unfold giN r; norm_num)

/-- `SUBGROUP_SIZE_FR` holds `256`. -/
theorem subgroup_size_o : ultrahonk_core.consistency.SUBGROUP_SIZE_FR ⦃ c =>
    Valid c ∧ fv c = 256 ⦄ := by
  unfold ultrahonk_core.consistency.SUBGROUP_SIZE_FR ultrahonk_core.types.SUBGROUP_SIZE
  have hcast : lift (UScalar.cast .U64 (256#usize)) ⦃ c => c.val = 256 ⦄ := by
    simp only [lift, spec_ok]; simp
  step with hcast as ⟨c, hc⟩
  apply spec_mono (Sumcheck.from_u64_const_spec c)
  rintro f ⟨hf, hf'⟩
  refine ⟨hf, ?_⟩
  rw [hf', hc]
  norm_num

end Consistency.Core
