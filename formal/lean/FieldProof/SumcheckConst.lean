import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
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

/-- `from_u64_const x` holds `x`. -/
theorem from_u64_const_spec (x : U64) :
    ultrahonk_core.field.Fr.from_u64_const x ⦃ c => Valid c ∧ fv c = x.val ⦄ := by
  unfold ultrahonk_core.field.Fr.from_u64_const
  step with small_spec x as ⟨a, ha, hv⟩
  have hx : x.val < 2^64 := by scalar_tac
  step with Products.to_mont_spec a ha (by omega) as ⟨c, hc, hm⟩
  exact ⟨hc, by rw [fv_of_modEq c x.val (by rwa [hv] at hm)]⟩

/-- `from_i64_const x` for negative `x` with `|x| = n` holds `-n`. -/
theorem from_i64_const_neg_spec (x : I64) (n : U64) (hx : x < 0#i64)
    (habs : core.num.I64.unsigned_abs x = ok n) :
    ultrahonk_core.field.Fr.from_i64_const x ⦃ c => Valid c ∧ fv c = -(n.val : F) ⦄ := by
  unfold ultrahonk_core.field.Fr.from_i64_const
  rw [habs]
  simp only [hx, ↓reduceIte]
  step with small_spec n as ⟨a, ha, hv⟩
  have hn : n.val < 2^64 := by scalar_tac
  step with Products.to_mont_spec a ha (by omega) as ⟨m, hm, hmv⟩
  step with sub_spec ultrahonk_core.field.mont.ZERO m valid_ZERO.1 hm as ⟨c, hc, hcv⟩
  refine ⟨hc, fv_of_eq c _ ?_⟩
  rw [valid_ZERO.2, hv] at *
  have e1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcv
  have e2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmv
  rw [Nat.cast_add, Nat.cast_zero] at e1
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, show (2 : F)^261 = Rm from rfl] at e2
  rw [e2] at e1
  linear_combination e1

/-- `from_i64_const (-k)` holds `-k` for a literal `k`. -/
macro "neg_const" : tactic => `(tactic| (
  apply from_i64_const_neg_spec
  · scalar_tac
  · simp only [core.num.I64.unsigned_abs, core.num.I64.wrapping_abs, core.num.I64.is_negative,
      core.num.I64.wrapping_neg]
    simp
    apply UScalar.eq_of_val_eq
    simp [IScalar.hcast_val_eq]))

/-- `MINUS_SQUARES` holds `-1, -4, -9, -16`. -/
theorem minus_squares_spec : MinusSquaresSpec := by
  unfold MinusSquaresSpec ultrahonk_core.sumcheck.MINUS_SQUARES
  step with (show ultrahonk_core.field.Fr.from_i64_const (-1)#i64
    ⦃ c => Valid c ∧ fv c = -((1#u64).val : F) ⦄ by neg_const) as ⟨f0, h0, e0⟩
  step with (show ultrahonk_core.field.Fr.from_i64_const (-4)#i64
    ⦃ c => Valid c ∧ fv c = -((4#u64).val : F) ⦄ by neg_const) as ⟨f1, h1, e1⟩
  step with (show ultrahonk_core.field.Fr.from_i64_const (-9)#i64
    ⦃ c => Valid c ∧ fv c = -((9#u64).val : F) ⦄ by neg_const) as ⟨f2, h2, e2⟩
  step with (show ultrahonk_core.field.Fr.from_i64_const (-16)#i64
    ⦃ c => Valid c ∧ fv c = -((16#u64).val : F) ⦄ by neg_const) as ⟨f3, h3, e3⟩
  intro j hj
  interval_cases j <;> simp_all

/-- An ASCII code of `0-9` or `a-f`. -/
def IsHex (n : ℕ) : Prop := (48 ≤ n ∧ n ≤ 57) ∨ (97 ≤ n ∧ n ≤ 102)

/-- The digit value of a hex ASCII code. -/
def hexVal (n : ℕ) : ℕ := if n ≤ 57 then n - 48 else n - 87

/-- `hex_digit` returns the digit value of a hex ASCII code. -/
theorem hex_digit_spec (c : U8) (h : IsHex c.val) :
    ultrahonk_core.field.hex_digit c ⦃ d => d.val = hexVal c.val ∧ d.val < 16 ⦄ := by
  unfold ultrahonk_core.field.hex_digit hexVal
  unfold IsHex at h
  step*

/-- Byte `i` that 64 hex digits encode. -/
def hexByte (s : Array U8 64#usize) (i : ℕ) : ℕ :=
  hexVal (s.val[2 * i]!).val * 16 + hexVal (s.val[2 * i + 1]!).val

/-- The hex loop writes byte `i` of `s` to `b[i]` for every `i < 32`. -/
theorem from_be_hex_loop_spec (s : Array U8 64#usize) (hs : ∀ k < 64, IsHex (s.val[k]!).val)
    (b : Array U8 32#usize) :
    ultrahonk_core.field.from_be_hex_loop s b 0#usize
      ⦃ b' => ∀ i < 32, (b'.val[i]!).val = hexByte s i ⦄ := by
  unfold ultrahonk_core.field.from_be_hex_loop
  apply loop.spec_decr_nat (measure := fun x => 32 - x.2.val)
    (inv := fun (b, i) => i.val ≤ 32 ∧ ∀ k < i.val, (b.val[k]!).val = hexByte s k)
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    unfold ultrahonk_core.field.from_be_hex_loop.body
    dsimp only
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨c1, hc1⟩
      have h1 : IsHex c1.val := by
        subst hc1; have := hs i1.val (by scalar_tac); rwa [getElem!_pos] at this
      step with hex_digit_spec c1 h1 as ⟨d1, hd1, hd1'⟩
      step as ⟨e1, he1⟩
      step as ⟨i5, hi5⟩
      step as ⟨c2, hc2⟩
      have h2 : IsHex c2.val := by
        subst hc2; have := hs i5.val (by scalar_tac); rwa [getElem!_pos] at this
      step with hex_digit_spec c2 h2 as ⟨d2, hd2, hd2'⟩
      step as ⟨o, ho⟩
      step as ⟨b', hb'⟩
      step as ⟨i9, hi9⟩
      have he : e1.val = d1.val * 16 := by
        have : U8.size = 256 := by simp [U8.size, U8.numBits]
        rw [he1, Nat.shiftLeft_eq, this]; omega
      have hov : o.val = hexByte s i.val := by
        have hlt : d2.val < 2^4 := by simpa using hd2'
        rw [ho, UScalar.val_or, he, show d1.val * 16 = d1.val <<< 4 by rw [Nat.shiftLeft_eq],
          ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq, hd1, hd2, hc1, hc2,
          ← getElem!_pos, ← getElem!_pos, hi5, hi1]
        simp [hexByte]
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro k hk
      rw [hb']
      by_cases hki : k = i.val
      · subst hki; simp_lists [hov]
      · have := hb k (by scalar_tac)
        simp_lists
        rw [← getElem!_pos]; exact this
    · have : i.val = 32 := by scalar_tac
      simp only [WP.spec_ok]
      rwa [this] at hb
  · simp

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

/-- Word `k` of the number that 64 hex digits encode. -/
def hexWord (s : Array U8 64#usize) (k : ℕ) : ℕ :=
  let o := 24 - 8 * k
  hexByte s o * 2^56 + hexByte s (o + 1) * 2^48 + hexByte s (o + 2) * 2^40
    + hexByte s (o + 3) * 2^32 + hexByte s (o + 4) * 2^24 + hexByte s (o + 5) * 2^16
    + hexByte s (o + 6) * 2^8 + hexByte s (o + 7)

/-- The number that 64 big-endian hex digits encode. -/
def hexNum (s : Array U8 64#usize) : ℕ :=
  hexWord s 0 + hexWord s 1 * 2^64 + hexWord s 2 * 2^128 + hexWord s 3 * 2^192

/-- `from_be_hex` of valid hex digits that encode `H < r` gives normalised limbs of value `H`. -/
theorem from_be_hex_spec (s : Array U8 64#usize) (hs : ∀ k < 64, IsHex (s.val[k]!).val)
    (H : ℕ) (hH : hexNum s = H) (hr : H < r) :
    ultrahonk_core.field.from_be_hex s ⦃ l => Limbs29 l ∧ value l = H ⦄ := by
  unfold ultrahonk_core.field.from_be_hex
  step with from_be_hex_loop_spec s hs _ as ⟨b, hb⟩
  step with from_be_bytes_spec b as ⟨l, hl, hv⟩
  have hw : ∀ k < 4, beWord b k = hexWord s k := by
    intro k hk
    interval_cases k <;> simp (disch := omega) only [beWord, hexWord, hb]
  rw [hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw 3 (by omega)] at hv
  have hlH : value l = H := by rw [hv, ← hH]; rfl
  step with is_canonical_spec l hl as ⟨c, hc⟩
  have : c = true := hc.mpr (by omega)
  subst this
  simp [hl, hlH]

/-- `Fr::from_be_hex` of valid hex digits that encode `H < r` holds `H`. -/
theorem fr_from_be_hex_spec (s : Array U8 64#usize) (hs : ∀ k < 64, IsHex (s.val[k]!).val)
    (H : ℕ) (hH : hexNum s = H) (hr : H < r) :
    ultrahonk_core.field.Fr.from_be_hex s ⦃ c => Valid c ∧ fv c = H ⦄ := by
  unfold ultrahonk_core.field.Fr.from_be_hex
  step with from_be_hex_spec s hs H hH hr as ⟨l, hl, hv⟩
  step with Products.to_mont_spec l hl (by rw [hv]; unfold r at hr; omega) as ⟨c, hc, hm⟩
  exact ⟨hc, fv_of_modEq c H (by rwa [hv] at hm)⟩

/-- A natural number `H` with `H * n ≡ 1 (mod r)` is `n⁻¹` in the field. -/
theorem cast_eq_inv (H n : ℕ) (h : H * n % r = 1) : (H : F) = (n : F)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← Nat.cast_mul, ← ZMod.natCast_mod, h, Nat.cast_one]

/-- `INV_FACTORIAL_7` holds `1 / 7!`. -/
theorem inv_factorial_7_spec : InvFactorial7Spec := by
  unfold InvFactorial7Spec ultrahonk_core.sumcheck.INV_FACTORIAL_7
  apply spec_mono (fr_from_be_hex_spec _ (by unfold IsHex; decide)
    0x2c3bfe5cebd0a9eb9f14f4f497651d85825c8d784b1a041a52513d139215f160
    (by decide) (by unfold r; norm_num))
  rintro c ⟨hc, hf⟩
  refine ⟨hc, ?_⟩
  rw [hf, cast_eq_inv _ 5040 (by unfold r; norm_num)]
  norm_num

/-- `INV_FACTORIAL_8` holds `1 / 8!`. -/
theorem inv_factorial_8_spec : InvFactorial8Spec := by
  unfold InvFactorial8Spec ultrahonk_core.sumcheck.INV_FACTORIAL_8
  apply spec_mono (fr_from_be_hex_spec _ (by unfold IsHex; decide)
    0x05877fcb9d7a153d73e29e9e92eca3b0b04b91af096340834a4a27a27242be2c
    (by decide) (by unfold r; norm_num))
  rintro c ⟨hc, hf⟩
  refine ⟨hc, ?_⟩
  rw [hf, cast_eq_inv _ 40320 (by unfold r; norm_num)]
  norm_num

/-- `POINTS[i]` holds `i`. -/
theorem points_spec : PointsSpec := by
  unfold PointsSpec ultrahonk_core.sumcheck.POINTS
  step with from_u64_const_spec 0#u64 as ⟨f0, h0, e0⟩
  step with from_u64_const_spec 1#u64 as ⟨f1, h1, e1⟩
  step with from_u64_const_spec 2#u64 as ⟨f2, h2, e2⟩
  step with from_u64_const_spec 3#u64 as ⟨f3, h3, e3⟩
  step with from_u64_const_spec 4#u64 as ⟨f4, h4, e4⟩
  step with from_u64_const_spec 5#u64 as ⟨f5, h5, e5⟩
  step with from_u64_const_spec 6#u64 as ⟨f6, h6, e6⟩
  step with from_u64_const_spec 7#u64 as ⟨f7, h7, e7⟩
  step with from_u64_const_spec 8#u64 as ⟨f8, h8, e8⟩
  intro i hi
  interval_cases i <;> simp_all

/-- `PAIR_OFFSETS` holds `6, 10, 12`. -/
theorem pair_offsets_spec : PairOffsetsSpec := by
  unfold PairOffsetsSpec ultrahonk_core.sumcheck.PAIR_OFFSETS
  step with from_u64_const_spec 6#u64 as ⟨f0, h0, e0⟩
  step with from_u64_const_spec 10#u64 as ⟨f1, h1, e1⟩
  step with from_u64_const_spec 12#u64 as ⟨f2, h2, e2⟩
  intro i hi
  interval_cases i <;> simp_all

end Sumcheck
