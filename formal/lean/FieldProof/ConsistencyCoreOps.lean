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

/-- `Fr::mul_add` of `Fr` operands with factors of bound `6`. -/
theorem mul_add_o (FB FD : ultrahonk_core.field.Factor A9)
    (hlb : ∀ x, FB.sealedBoundInst.ReprInst.limbs x = ok x)
    (hld : ∀ x, FD.sealedBoundInst.ReprInst.limbs x = ok x)
    (a b c d : A9) (ha : Valid a) (hb : Fac 6 b) (hc : Valid c) (hd : Fac 6 d) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement FB FD a b c d ⦃ e =>
        Valid e ∧ fv e = fv a * fv b + fv c * fv d ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add.default
  simp only [hlb, hld, ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedWrap.wrap]
  have hB : value a * value b + value c * value d ≤ 168 * r^2 := by
    have m1 := Nat.mul_le_mul ha.2.le hb.2
    have m2 := Nat.mul_le_mul hc.2.le hd.2
    have : 2 * r * (6 * r) + 2 * r * (6 * r) = 24 * r^2 := by ring
    omega
  step with mma_spec a b c d ha.1 hb.1 hc.1 hd.1 hB as ⟨e, he, ee⟩
  refine ⟨he, ?_⟩
  unfold fv
  unfold pv at ee
  rw [ee]
  unfold fv
  ring

/-- `Fr::mul_add` with two `Fr` factors. -/
theorem mul_add_ff (a b c d : A9) (ha : Valid a) (hb : Valid b) (hc : Valid c) (hd : Valid d) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ fv e = fv a * fv b + fv c * fv d ⦄ :=
  mul_add_o _ _ (fun _ => rfl) (fun _ => rfl) a b c d ha (fac6_of_lz (lz_of_valid hb)) hc
    (fac6_of_lz (lz_of_valid hd))

/-- `Fr::mul_add` with a `Difference` and an `Fr` factor. -/
theorem mul_add_df (a b c d : A9) (ha : Valid a) (hb : Fac 6 b) (hc : Valid c) (hd : Valid d) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Difference.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ fv e = fv a * fv b + fv c * fv d ⦄ :=
  mul_add_o _ _ (fun _ => rfl) (fun _ => rfl) a b c d ha hb hc (fac6_of_lz (lz_of_valid hd))

/-- `Fr::mul_add` with a `Difference` and a `Sum` factor. -/
theorem mul_add_ds (a b c d : A9) (ha : Valid a) (hb : Fac 6 b) (hc : Valid c) (hd : Lz d) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Difference.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ fv e = fv a * fv b + fv c * fv d ⦄ :=
  mul_add_o _ _ (fun _ => rfl) (fun _ => rfl) a b c d ha hb hc (fac6_of_lz hd)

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

/-- `Q` holds `g^-1`. -/
theorem q_o : ultrahonk_core.consistency.Q ⦃ c => Valid c ∧ fv c = gi ⦄ := by
  unfold ultrahonk_core.consistency.Q
  exact generator_inverse_o

/-- `Fr::from_be_hex` of valid hex digits that encode `H < r` holds `y`, if `H` is `y` in the
field. -/
theorem from_be_hex_o (s : Array U8 64#usize) (H : ℕ) (y : F)
    (hs : ∀ k < 64, Sumcheck.IsHex (s.val[k]!).val) (hH : Sumcheck.hexNum s = H) (hr : H < r)
    (hy : (H : F) = y) :
    ultrahonk_core.field.Fr.from_be_hex s ⦃ c => Valid c ∧ fv c = y ⦄ :=
  spec_mono (Sumcheck.fr_from_be_hex_spec s hs H hH hr) fun _ ⟨hc, e⟩ => ⟨hc, e.trans hy⟩

/-- Numbers with the same residue are equal in the field. -/
theorem cast_eq_of_mod {a b : ℕ} (h : a % r = b % r) : (a : F) = b :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- Numbers whose sum has residue zero are opposite in the field. -/
theorem cast_eq_neg_of_mod {a b : ℕ} (h : (a + b) % r = 0) : (a : F) = -(b : F) := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)

/-- `Q2` holds `g^-2`. -/
theorem q2_o : ultrahonk_core.consistency.Q2 ⦃ c => Valid c ∧ fv c = gi ^ 2 ⦄ := by
  unfold ultrahonk_core.consistency.Q2
  exact from_be_hex_o _ 0x1641c0537969b732427c045f5def8b04aa4f964aa49e95bddddf985fc64427d7 _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_of_mod (b := giN ^ 2) (by unfold giN r; norm_num)).trans (by push_cast; rfl))

/-- `Q3` holds `g^-3`. -/
theorem q3_o : ultrahonk_core.consistency.Q3 ⦃ c => Valid c ∧ fv c = gi ^ 3 ⦄ := by
  unfold ultrahonk_core.consistency.Q3
  exact from_be_hex_o _ 0x1f7f913b21a6ea5788486e325df639be529492e3777d55b61d6b5eb12b8c07ff _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_of_mod (b := giN ^ 3) (by unfold giN r; norm_num)).trans (by push_cast; rfl))

/-- `D1` holds `1 + g^-1 + g^-2`. -/
theorem d1_o : ultrahonk_core.consistency.D1 ⦃ c => Valid c ∧ fv c = 1 + gi + gi ^ 2 ⦄ := by
  unfold ultrahonk_core.consistency.D1
  exact from_be_hex_o _ 0x062945080c5b11dbeea0d9821550e88e2768a6c8b1f7a9b70329f808d96e1dad _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_of_mod (b := 1 + giN + giN ^ 2) (by unfold giN r; norm_num)).trans
      (by push_cast; rfl))

/-- `D2` holds `g^-1 + g^-2 + g^-3`. -/
theorem d2_o :
    ultrahonk_core.consistency.D2 ⦃ c => Valid c ∧ fv c = gi + gi ^ 2 + gi ^ 3 ⦄ := by
  unfold ultrahonk_core.consistency.D2
  exact from_be_hex_o _ 0x25a8d6432e01fc3376e947b47347224c79fd39ac2974ff6d209556ba04fa25ab _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_of_mod (b := giN + giN ^ 2 + giN ^ 3) (by unfold giN r; norm_num)).trans
      (by push_cast; rfl))

/-- `B0` holds `-(g^-1 + g^-2)`. -/
theorem b0_o : ultrahonk_core.consistency.B0 ⦃ c => Valid c ∧ fv c = -(gi + gi ^ 2) ⦄ := by
  unfold ultrahonk_core.consistency.B0
  exact from_be_hex_o _ 0x2a3b096ad4d68e4dc9af6c346c306fcf00cb417fc7c1c6da40b7fd8b1691e255 _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_neg_of_mod (b := giN + giN ^ 2) (by unfold giN r; norm_num)).trans
      (by push_cast; rfl))

/-- `B1` holds `-(1 + g^-2)`. -/
theorem b1_o : ultrahonk_core.consistency.B1 ⦃ c => Valid c ∧ fv c = -(1 + gi ^ 2) ⦄ := by
  unfold ultrahonk_core.consistency.B1
  exact from_be_hex_o _ 0x1a228e1f67c7e8f775d441572391cd587de451fdd51adad366025d3429bbd829 _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_neg_of_mod (b := 1 + giN ^ 2) (by unfold giN r; norm_num)).trans
      (by push_cast; rfl))

/-- `B2` holds `-(1 + g^-1)`. -/
theorem b2_o : ultrahonk_core.consistency.B2 ⦃ c => Valid c ∧ fv c = -(1 + gi) ⦄ := by
  unfold ultrahonk_core.consistency.B2
  exact from_be_hex_o _ 0x10187b4b6d0ea55653db2add489ea27682e6ef81f2a6ec06dab5a056ecd60a2a _
    (by unfold Sumcheck.IsHex; decide) (by decide) (by unfold r; norm_num)
    ((cast_eq_neg_of_mod (b := 1 + giN) (by unfold giN r; norm_num)).trans (by push_cast; rfl))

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
