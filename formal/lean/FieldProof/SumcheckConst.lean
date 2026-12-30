import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
/-! What the constants of `ultrahonk_core::sumcheck` hold. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck

/-- `2^261` is a unit of the field. -/
theorem Rm_ne_zero : Rm ≠ 0 := by
  unfold Rm
  apply pow_ne_zero
  intro h
  have : ((2 : ℕ) : F) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  unfold r at this; omega

/-- A value equal to `y * 2^261` in the field holds `y`. -/
theorem fv_of_eq (c : Array U32 9#usize) (y : F) (h : (value c : F) = y * Rm) : fv c = y := by
  unfold fv
  rw [h, mul_assoc, mul_inv_cancel₀ Rm_ne_zero, mul_one]

/-- A Montgomery value `x * 2^261` holds the field element `x`. -/
theorem fv_of_modEq (c : Array U32 9#usize) (x : ℕ) (h : value c ≡ x * 2^261 [MOD r]) :
    fv c = x := by
  apply fv_of_eq
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rfl

/-- `ZERO` is a kernel operand of value `0`. -/
theorem valid_ZERO : Valid ultrahonk_core.field.mont.ZERO ∧ value ultrahonk_core.field.mont.ZERO = 0 := by
  have hl : ∀ j < 9, limb ultrahonk_core.field.mont.ZERO j = 0 := by
    intro j hj
    unfold limb ultrahonk_core.field.mont.ZERO
    interval_cases j <;> simp [Array.repeat]
  have hv : value ultrahonk_core.field.mont.ZERO = 0 := (Carry.value_eq_zero_iff _).mpr hl
  refine ⟨⟨fun j hj => by rw [hl j hj]; norm_num, by rw [hv]; unfold r; norm_num⟩, hv⟩

/-- `small x` holds `x`. -/
theorem small_spec (x : U64) :
    ultrahonk_core.field.small x ⦃ c => Limbs29 c ∧ value c = x.val ⦄ := by
  unfold ultrahonk_core.field.small
  apply spec_mono (from_words_spec _)
  rintro c ⟨hc, hv⟩
  refine ⟨hc, ?_⟩
  rw [hv]
  simp [Finset.sum_range_succ]

/-- `from_i64_const (-k)` holds `-k` for a literal `k`. -/
macro "neg_const" : tactic => `(tactic| (
  apply from_i64_const_neg_spec
  · scalar_tac
  · simp only [core.num.I64.unsigned_abs, core.num.I64.wrapping_abs, core.num.I64.is_negative,
      core.num.I64.wrapping_neg]
    simp
    apply UScalar.eq_of_val_eq
    simp [IScalar.hcast_val_eq]))

/-- `fromLEBytes (b :: l)` is `b + 256 * fromLEBytes l`. -/
theorem fromLEBytes_cons (b : Byte) (l : List Byte) :
    (BitVec.fromLEBytes (b :: l)).toNat = b.toNat + 256 * (BitVec.fromLEBytes l).toNat := by
  have hb : b.toNat < 2^8 := b.isLt
  have hl : (BitVec.fromLEBytes l).toNat < 2^(8 * l.length) := (BitVec.fromLEBytes l).isLt
  have hpow : 2^(8 * (b :: l).length) = 2^(8 * l.length) * 2^8 := by
    rw [← pow_add]; congr 1
  rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth]
  have h1 := Nat.one_le_two_pow (n := 8 * l.length)
  rw [Nat.mod_eq_of_lt (a := b.toNat) (by rw [hpow]; nlinarith),
    Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes l).toNat) (by rw [hpow]; nlinarith),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [hpow]; nlinarith), Nat.lor_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  ring

/-- `u64::from_be_bytes` of eight bytes is their big-endian number. -/
theorem from_be_bytes8_spec (x0 x1 x2 x3 x4 x5 x6 x7 : U8) (h) :
    lift (core.num.U64.from_be_bytes (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h))
      ⦃ y => y.val = x0.val * 2^56 + x1.val * 2^48 + x2.val * 2^40 + x3.val * 2^32
        + x4.val * 2^24 + x5.val * 2^16 + x6.val * 2^8 + x7.val ⦄ := by
  simp only [lift, WP.spec_ok, core.num.U64.from_be_bytes, UScalar.val]
  rw [BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast]
  show (BitVec.fromLEBytes (List.map U8.bv [x0, x1, x2, x3, x4, x5, x6, x7]).reverse).toNat = _
  rw [show (List.map U8.bv [x0, x1, x2, x3, x4, x5, x6, x7]).reverse
    = [x7.bv, x6.bv, x5.bv, x4.bv, x3.bv, x2.bv, x1.bv, x0.bv] from rfl]
  simp only [fromLEBytes_cons]
  simp only [BitVec.fromLEBytes, BitVec.toNat_ofNat, Nat.zero_mod]
  ring

/-- Word `k` of a big-endian 32-byte number: bytes `24 - 8k` to `31 - 8k`. -/
def beWord (b : Array U8 32#usize) (k : ℕ) : ℕ :=
  let o := 24 - 8 * k
  (b.val[o]!).val * 2^56 + (b.val[o + 1]!).val * 2^48 + (b.val[o + 2]!).val * 2^40
    + (b.val[o + 3]!).val * 2^32 + (b.val[o + 4]!).val * 2^24 + (b.val[o + 5]!).val * 2^16
    + (b.val[o + 6]!).val * 2^8 + (b.val[o + 7]!).val

/-- `be_words` splits 32 big-endian bytes into four little-endian-ordered words. -/
theorem be_words_spec (b : Array U8 32#usize) :
    ultrahonk_core.field.be_words b ⦃ w => ∀ k < 4, (w.val[k]!).val = beWord b k ⦄ := by
  unfold ultrahonk_core.field.be_words ultrahonk_core.field.be_words_loop
  apply loop.spec_decr_nat (measure := fun x => 4 - x.2.val)
    (inv := fun (w, j) => j.val ≤ 4 ∧ ∀ k < j.val, (w.val[k]!).val = beWord b k)
  · rintro ⟨w, j⟩ ⟨hj, hw⟩
    unfold ultrahonk_core.field.be_words_loop.body
    dsimp only
    split
    · have hj4 : j.val < 4 := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨o, ho⟩
      step as ⟨y0, hy0⟩
      step as ⟨p1, hp1⟩
      step as ⟨y1, hy1⟩
      step as ⟨p2, hp2⟩
      step as ⟨y2, hy2⟩
      step as ⟨p3, hp3⟩
      step as ⟨y3, hy3⟩
      step as ⟨p4, hp4⟩
      step as ⟨y4, hy4⟩
      step as ⟨p5, hp5⟩
      step as ⟨y5, hy5⟩
      step as ⟨p6, hp6⟩
      step as ⟨y6, hy6⟩
      step as ⟨p7, hp7⟩
      step as ⟨y7, hy7⟩
      step with from_be_bytes8_spec as ⟨x, hx⟩
      step as ⟨w', hw'⟩
      step as ⟨j', hj'⟩
      have hxv : x.val = beWord b j.val := by
        rw [hx, hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, ← getElem!_pos, ← getElem!_pos,
          ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos,
          ← getElem!_pos, hp1, hp2, hp3, hp4, hp5, hp6, hp7, ho, hi]
        rfl
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [hw']
      by_cases hkj : k = j.val
      · subst hkj; simp_lists [hxv]
      · have := hw k (by scalar_tac)
        simp_lists
        rw [← getElem!_pos]; exact this
    · have : j.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this] at hw
  · simp

/-- `from_be_bytes` gives normalised limbs of the big-endian number of `b`. -/
theorem from_be_bytes_spec (b : Array U8 32#usize) :
    ultrahonk_core.field.from_be_bytes b ⦃ c => Limbs29 c ∧
      value c = beWord b 0 + beWord b 1 * 2^64 + beWord b 2 * 2^128 + beWord b 3 * 2^192 ⦄ := by
  unfold ultrahonk_core.field.from_be_bytes
  step with be_words_spec b as ⟨w, hw⟩
  apply spec_mono (from_words_spec w)
  rintro c ⟨hc, hv⟩
  refine ⟨hc, ?_⟩
  rw [hv]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hw 0 (by omega), hw 1 (by omega),
    hw 2 (by omega), hw 3 (by omega)]
  ring

end Sumcheck
