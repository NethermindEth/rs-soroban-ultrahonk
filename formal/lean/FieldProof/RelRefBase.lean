import FieldProof.SumcheckRef
import FieldProof.RelDefs
/-! Field specs of the operators and constants of `Zr` in `src/reference_relations.rs`. Each
spec carries the field value as a ghost argument, so `step*` builds the value of a whole
function. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel
open Sumcheck
open Claims (U4)

/-- A reference value: below `r`, holding `v`. -/
def RV (x : U4) (v : F) : Prop := u256 x < r ∧ (u256 x : F) = v

/-- `add_mod` on reference values. -/
theorem add_rv (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference.add_mod a b ⦃ z => RV z (x + y) ⦄ :=
  spec_mono (add_mod_F a b ha.1 hb.1) fun z ⟨hz, e⟩ => ⟨hz, by rw [e, ha.2, hb.2]⟩

/-- `sub_mod` on reference values. -/
theorem sub_rv (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference.sub_mod a b ⦃ z => RV z (x - y) ⦄ :=
  spec_mono (sub_mod_F a b ha.1 hb.1) fun z ⟨hz, e⟩ => ⟨hz, by rw [e, ha.2, hb.2]⟩

/-- `mul_mod` on reference values. -/
theorem mul_rv (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference.mul_mod a b ⦃ z => RV z (x * y) ⦄ :=
  spec_mono (mul_mod_F a b) fun z ⟨hz, e⟩ => ⟨hz, by rw [e, ha.2, hb.2]⟩

/-- Generates the spec of one `Zr` operator impl from the spec of its `mod` function. -/
macro "zr_op" f:ident spec:ident : tactic => `(tactic| (
  unfold $f
  apply spec_bind ($spec _ _ _ _ ‹_› ‹_›); intro z hz
  exact (WP.spec_ok _).mpr hz))

@[step] theorem add_zz (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference_relations.Zr.Insts.CoreOpsArithAddZrZr.add a b ⦃ z => RV z (x + y) ⦄ := by
  zr_op reference_relations.Zr.Insts.CoreOpsArithAddZrZr.add add_rv

@[step] theorem add_zs (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference_relations.Zr.Insts.CoreOpsArithAddShared0ZrZr.add a b ⦃ z => RV z (x + y) ⦄ := by
  zr_op reference_relations.Zr.Insts.CoreOpsArithAddShared0ZrZr.add add_rv

@[step] theorem add_sz (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    Shared0Zr.Insts.CoreOpsArithAddZrZr.add a b ⦃ z => RV z (x + y) ⦄ := by
  zr_op Shared0Zr.Insts.CoreOpsArithAddZrZr.add add_rv

@[step] theorem add_ss (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    Shared1Zr.Insts.CoreOpsArithAddShared0ZrZr.add a b ⦃ z => RV z (x + y) ⦄ := by
  zr_op Shared1Zr.Insts.CoreOpsArithAddShared0ZrZr.add add_rv

@[step] theorem sub_zz (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference_relations.Zr.Insts.CoreOpsArithSubZrZr.sub a b ⦃ z => RV z (x - y) ⦄ := by
  zr_op reference_relations.Zr.Insts.CoreOpsArithSubZrZr.sub sub_rv

@[step] theorem sub_zs (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference_relations.Zr.Insts.CoreOpsArithSubShared0ZrZr.sub a b ⦃ z => RV z (x - y) ⦄ := by
  zr_op reference_relations.Zr.Insts.CoreOpsArithSubShared0ZrZr.sub sub_rv

@[step] theorem sub_sz (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    Shared0Zr.Insts.CoreOpsArithSubZrZr.sub a b ⦃ z => RV z (x - y) ⦄ := by
  zr_op Shared0Zr.Insts.CoreOpsArithSubZrZr.sub sub_rv

@[step] theorem sub_ss (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    Shared1Zr.Insts.CoreOpsArithSubShared0ZrZr.sub a b ⦃ z => RV z (x - y) ⦄ := by
  zr_op Shared1Zr.Insts.CoreOpsArithSubShared0ZrZr.sub sub_rv

@[step] theorem mul_zz (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference_relations.Zr.Insts.CoreOpsArithMulZrZr.mul a b ⦃ z => RV z (x * y) ⦄ := by
  zr_op reference_relations.Zr.Insts.CoreOpsArithMulZrZr.mul mul_rv

@[step] theorem mul_zs (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    reference_relations.Zr.Insts.CoreOpsArithMulShared0ZrZr.mul a b ⦃ z => RV z (x * y) ⦄ := by
  zr_op reference_relations.Zr.Insts.CoreOpsArithMulShared0ZrZr.mul mul_rv

@[step] theorem mul_sz (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    Shared0Zr.Insts.CoreOpsArithMulZrZr.mul a b ⦃ z => RV z (x * y) ⦄ := by
  zr_op Shared0Zr.Insts.CoreOpsArithMulZrZr.mul mul_rv

@[step] theorem mul_ss (a b : U4) (x y : F) (ha : RV a x) (hb : RV b y) :
    Shared1Zr.Insts.CoreOpsArithMulShared0ZrZr.mul a b ⦃ z => RV z (x * y) ⦄ := by
  zr_op Shared1Zr.Insts.CoreOpsArithMulShared0ZrZr.mul mul_rv

/-- `from_words` of four literal words that encode `n < r`. -/
theorem from_words_rv (w0 w1 w2 w3 : U64) (n : ℕ)
    (hn : w0.val + w1.val * 2^64 + w2.val * 2^128 + w3.val * 2^192 = n) (hr : n < r) :
    crypto_bigint.uint.Uint.from_words (Array.make 4#usize [w0, w1, w2, w3])
      ⦃ z => RV z (n : F) ⦄ := by
  apply spec_mono (Library.from_words_spec _); intro z hz
  have e := Claims.u256_of_words z _ hz
  simp [Finset.sum_range_succ] at e
  have e' : u256 z = n := by rw [e, ← hn]; ring
  exact ⟨by omega, by rw [e']⟩

@[step] theorem zr_one : reference_relations.Zr.one ⦃ z => RV z 1 ⦄ := by
  unfold reference_relations.Zr.one
  apply spec_bind (from_words_rv _ _ _ _ 1 (by simp) (by unfold r; norm_num)); intro z hz
  exact (WP.spec_ok _).mpr (by simpa using hz)

@[step] theorem zr_zero : reference_relations.Zr.zero ⦃ z => RV z 0 ⦄ := by
  unfold reference_relations.Zr.zero
  apply spec_bind (from_words_rv 0#u64 0#u64 0#u64 0#u64 0 (by simp) (by unfold r; norm_num))
  · intro z hz
    exact (WP.spec_ok _).mpr (by simpa using hz)

@[step] theorem zr_from_u64 (x : U64) :
    reference_relations.Zr.from_u64 x ⦃ z => RV z x.val ⦄ := by
  unfold reference_relations.Zr.from_u64
  have : x.val < 2^64 := by scalar_tac
  apply spec_bind (from_words_rv _ _ _ _ x.val (by simp) (by unfold r; omega)); intro z hz
  exact (WP.spec_ok _).mpr hz

@[step] theorem zr_neg_half : reference_relations.Zr.neg_half ⦃ z => RV z NH ⦄ := by
  unfold reference_relations.Zr.neg_half
  apply spec_bind (from_words_rv _ _ _ _
    0x183227397098d014dc2822db40c0ac2e9419f4243cdcb848a1f0fac9f8000000 (by simp)
    (by unfold r; norm_num)); intro z hz
  exact (WP.spec_ok _).mpr hz

/-- `r - k` is `-k` in the field. -/
theorem cast_r_sub (k : ℕ) (hk : k ≤ r) : ((r - k : ℕ) : F) = -(k : F) := by
  rw [Nat.cast_sub hk, ZMod.natCast_self, zero_sub]

@[step] theorem zr_minus_one : reference_relations.Zr.minus_one ⦃ z => RV z (-1) ⦄ := by
  unfold reference_relations.Zr.minus_one
  apply spec_bind (from_words_rv _ _ _ _ (r - 1) (by unfold r; simp)
    (by unfold r; norm_num)); intro z hz
  exact (WP.spec_ok _).mpr (by rw [cast_r_sub 1 (by unfold r; norm_num)] at hz; simpa using hz)

@[step] theorem zr_minus_two : reference_relations.Zr.minus_two ⦃ z => RV z (-2) ⦄ := by
  unfold reference_relations.Zr.minus_two
  apply spec_bind (from_words_rv _ _ _ _ (r - 2) (by unfold r; simp)
    (by unfold r; norm_num)); intro z hz
  exact (WP.spec_ok _).mpr (by rw [cast_r_sub 2 (by unfold r; norm_num)] at hz; simpa using hz)

@[step] theorem zr_minus_three : reference_relations.Zr.minus_three ⦃ z => RV z (-3) ⦄ := by
  unfold reference_relations.Zr.minus_three
  apply spec_bind (from_words_rv _ _ _ _ (r - 3) (by unfold r; simp)
    (by unfold r; norm_num)); intro z hz
  exact (WP.spec_ok _).mpr (by rw [cast_r_sub 3 (by unfold r; norm_num)] at hz; simpa using hz)

end Rel
