import FieldProof.SumcheckDefs
import FieldProof.Extraction.Funs
import FieldProof.ClaimsBase
import FieldProof.ClaimsPow
import FieldProof.ClaimsSop
/-! What the round functions of `ultrahonk_core::sumcheck` compute, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Round

/-- `2^261` is a unit of the field. -/
theorem rm_ne : Rm ≠ 0 := by
  unfold Rm
  apply pow_ne_zero
  intro h
  have : ((2 : ℕ) : F) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  unfold r at this; omega

/-- A Montgomery product `c * 2^261 ≡ x` holds `x / 2^261`. -/
theorem cast_mont {c x : ℕ} (h : c * 2^261 ≡ x [MOD r]) : (c : F) = (x : F) * Rm⁻¹ := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at e
  rw [← e, show (2 : F)^261 = Rm from rfl, mul_assoc, mul_inv_cancel₀ rm_ne, mul_one]

/-- An array of nine limbs. -/
abbrev A9 := Array U32 9#usize

/-- A factor operand: limbs below `3 * 2^29` and value at most `k r`. -/
def Fac (k : ℕ) (b : A9) : Prop := (∀ j < 9, limb b j < 3 * 2^29) ∧ value b ≤ k * r

/-- A reduced operand is a factor of bound `2`. -/
theorem fac_of_valid {a : A9} (ha : Valid a) : Fac 2 a :=
  ⟨fun j hj => by have := ha.1 j hj; omega, ha.2.le⟩

/-- The field element of a value that is zero modulo `r`. -/
theorem cast_zero_iff (n : ℕ) : n % r = 0 ↔ (n : F) = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- An `Fr` holds zero exactly when its value is zero in the field. -/
theorem fv_eq_zero_iff (a : A9) : fv a = 0 ↔ (value a : F) = 0 := by
  unfold fv
  simp [rm_ne]

/-- `pv c = pv a * fv b` gives `fv c = fv a * fv b`. -/
theorem fv_of_pv {a b c : A9} (h : pv c = pv a * fv b) : fv c = fv a * fv b := by
  unfold fv pv at *; rw [h]; ring

/-- `mont_mul` of `a` with limbs below `2^30` and a factor `b`, product at most `24 r^2`. -/
theorem mul_spec (a b : A9) (ha : ∀ j < 9, limb a j < 2^30) (hb : ∀ j < 9, limb b j < 3 * 2^29)
    (hab : value a * value b ≤ 24 * r^2) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ pv c = pv a * fv b ⦄ := by
  apply spec_mono (Products.mont_mul_sum_diff a b ha hb hab)
  rintro c ⟨hc, e⟩
  refine ⟨hc, ?_⟩
  unfold pv fv
  rw [cast_mont e]; push_cast; ring

/-- `a - b + 4r` with no borrow, in the field. -/
theorem fr_sub_lazy (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.sub_lazy a b ⦃ d => Fac 6 d ∧ fv d = fv a - fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.sub_lazy
  step with _root_.sub_lazy_spec a b ha.1 hb as ⟨d, hd, e⟩
  have := ha.2
  refine ⟨⟨hd, by omega⟩, ?_⟩
  have e' : (value d : F) + value b = value a + 4 * (r : F) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : F)) e
  rw [ZMod.natCast_self, mul_zero, add_zero] at e'
  unfold fv; rw [← e']; ring

/-- `a + b` with no carry, in the field. -/
theorem fr_add_lazy (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.add_lazy a b ⦃ s =>
      (∀ j < 9, limb s j < 2^30) ∧ value s < 4 * r ∧ fv s = fv a + fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.add_lazy
  step with _root_.add_lazy_spec a b ha.1 hb.1 as ⟨s, hs, e⟩
  have := ha.2; have := hb.2
  refine ⟨hs, by omega, ?_⟩
  unfold fv; rw [e]; push_cast; ring

/-- The zero test of a reduced `Fr`, in the field. -/
theorem fr_is_zero (a : A9) (ha : Valid a) :
    ultrahonk_core.field.Fr.is_zero a ⦃ z => (z = true ↔ fv a = 0) ⦄ := by
  unfold ultrahonk_core.field.Fr.is_zero
  apply spec_mono (_root_.is_zero_spec a ha)
  intro z hz
  rw [hz, fv_eq_zero_iff, cast_zero_iff]

/-- `mont_mul_add` of `a`, `c` with limbs below `2^29` and factors `b`, `d`, in the field. -/
theorem mma_spec (a b c d : A9) (ha : Limbs29 a) (hb : ∀ j < 9, limb b j < 3 * 2^29)
    (hc : Limbs29 c) (hd : ∀ j < 9, limb d j < 3 * 2^29)
    (hS : value a * value b + value c * value d ≤ 168 * r^2) :
    ultrahonk_core.field.mont.mont_mul_add a b c d ⦃ e =>
      Valid e ∧ pv e = pv a * fv b + pv c * fv d ⦄ := by
  apply spec_mono (Products.mont_mul_add_contract a b c d ha hb hc hd hS)
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  unfold pv fv
  rw [cast_mont h]; push_cast; ring

/-- The signed scale factor: `-k` when `neg`, else `k`. -/
def sg (neg : Bool) (k : U32) : F := if neg then -(k.val : F) else k.val

/-- `scale` of a reduced `a`, in the field: `sg neg k * a`, value at most `2 k r`. -/
theorem scale_f (a : A9) (k : U32) (neg : Bool) (ha : Valid a) (hk : k.val ≤ 35) :
    ultrahonk_core.field.mont.scale a k neg ⦃ c =>
      Limbs29 c ∧ value c ≤ k.val * (2 * r) ∧ pv c = sg neg k * pv a ⦄ := by
  apply spec_mono (_root_.scale_spec a k neg ha hk)
  rintro c ⟨hc, -, e⟩
  have := ha.2
  refine ⟨hc, ?_, ?_⟩
  · rw [e]; apply Nat.mul_le_mul_left; split <;> omega
  · unfold pv sg; rw [e]
    split
    · rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast
      rw [ZMod.natCast_self]; ring
    · push_cast; ring

/-- `mul_add_scaled` on `Plain`: `sg ka * a * b + sg kc * c * d`, after its bound checks. -/
theorem mas_spec (KA KC : I32) (FB FD : ultrahonk_core.field.Factor A9) (ka kc nb nd : U32)
    (hKA : core.num.I32.unsigned_abs KA = ok ka) (hKC : core.num.I32.unsigned_abs KC = ok kc)
    (hlb : ∀ x, FB.sealedBoundInst.ReprInst.limbs x = ok x)
    (hld : ∀ x, FD.sealedBoundInst.ReprInst.limbs x = ok x)
    (hnb : FB.sealedBoundInst.BOUND = ok nb) (hnd : FD.sealedBoundInst.BOUND = ok nd)
    (hka : ka.val ≤ 35) (hkc : kc.val ≤ 35) (hnb6 : nb.val ≤ 6) (hnd6 : nd.val ≤ 6)
    (hS : 2 * (ka.val * nb.val + kc.val * nd.val) ≤ 168)
    (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac nb.val b) (hd : Fac nd.val d) :
    ultrahonk_core.field.Element.mul_add_scaled.default KA KC
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement FB FD a b c d ⦃ e =>
        Valid e ∧ pv e = sg (decide (KA < 0#i32)) ka * pv a * fv b
          + sg (decide (KC < 0#i32)) kc * pv c * fv d ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add_scaled.default
  simp only [hKA, hKC, hlb, hld, hnb, hnd]
  have hk1 : ka ≤ ultrahonk_core.field.mont.SCALE_MAX := by
    unfold ultrahonk_core.field.mont.SCALE_MAX; scalar_tac
  have hk2 : kc ≤ ultrahonk_core.field.mont.SCALE_MAX := by
    unfold ultrahonk_core.field.mont.SCALE_MAX; scalar_tac
  step*
  simp only [ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldSealedWrap.wrap]
  step with scale_f a ka _ ha hka as ⟨a2, h2, v2, e2⟩
  step with scale_f c kc _ hc hkc as ⟨a5, h5, v5, e5⟩
  have hB : value a2 * value b + value a5 * value d ≤ 168 * r^2 := by
    have m1 := Nat.mul_le_mul v2 hb.2
    have m2 := Nat.mul_le_mul v5 hd.2
    have m3 := Nat.mul_le_mul_right (r^2) hS
    have : ka.val * (2 * r) * (nb.val * r) + kc.val * (2 * r) * (nd.val * r)
        = 2 * (ka.val * nb.val + kc.val * nd.val) * r^2 := by ring
    omega
  step with mma_spec a2 b a5 d h2 hb.1 h5 hd.1 hB as ⟨e, he, ee⟩
  refine ⟨he, ?_⟩
  rw [ee, e2, e5]

/-- `unsigned_abs` of a literal, step by step. -/
macro "uabs" : tactic => `(tactic| ((simp [core.num.I32.unsigned_abs,
  core.num.I32.wrapping_abs, core.num.I32.is_negative, core.num.I32.wrapping_neg]) <;> decide))

/-- `Fr::BOUND` is `2`. -/
theorem bound_fr : ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor.sealedBoundInst.BOUND
    = ok 2#u32 := by
  unfold ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedBound
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedBound.BOUND
  rfl

/-- `Sum::BOUND` is `4`. -/
theorem bound_sum : ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor.sealedBoundInst.BOUND
    = ok 4#u32 := by
  unfold ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor
    ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldSealedBound
    ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldSealedBound.BOUND
  rfl

/-- `mul_add_scaled::<1, -7>` with a sum `b` and a reduced `d`. -/
theorem mas_1_m7 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 4 b) (hd : Fac 2 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default 1#i32 (-7)#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = 1 * pv a * fv b + (-7) * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec 1#i32 (-7)#i32 _ _ 1#u32 7#u32 4#u32 2#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_sum bound_fr (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add_scaled::<3, -5>` with a sum `b` and a sum `d`. -/
theorem mas_3_m5 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 4 b)
    (hd : Fac 4 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default 3#i32 (-5)#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = 3 * pv a * fv b + (-5) * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec 3#i32 (-5)#i32 _ _ 3#u32 5#u32 4#u32 4#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_sum bound_sum (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add_scaled::<1, 7>` with a reduced `b` and a reduced `d`. -/
theorem mas_1_7 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 2 b)
    (hd : Fac 2 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default 1#i32 7#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = 1 * pv a * fv b + 7 * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec 1#i32 7#i32 _ _ 1#u32 7#u32 2#u32 2#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_fr bound_fr (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add_scaled::<-2, 1>` with a sum `b` and a sum `d`. -/
theorem mas_m2_1 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 4 b)
    (hd : Fac 4 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default (-2)#i32 1#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = (-2) * pv a * fv b + 1 * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec (-2)#i32 1#i32 _ _ 2#u32 1#u32 4#u32 4#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_sum bound_sum (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add_scaled::<-8, 1>` with a sum `b` and a sum `d`. -/
theorem mas_m8_1 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 4 b)
    (hd : Fac 4 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default (-8)#i32 1#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = (-8) * pv a * fv b + 1 * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec (-8)#i32 1#i32 _ _ 8#u32 1#u32 4#u32 4#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_sum bound_sum (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add_scaled::<28, 1>` with a reduced `b` and a reduced `d`. -/
theorem mas_28_1 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 2 b)
    (hd : Fac 2 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default 28#i32 1#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = 28 * pv a * fv b + 1 * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec 28#i32 1#i32 _ _ 28#u32 1#u32 2#u32 2#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_fr bound_fr (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add_scaled::<1, 35>` with a reduced `b` and a reduced `d`. -/
theorem mas_1_35 (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac 2 b)
    (hd : Fac 2 d) :
    ultrahonk_core.field.Element.mul_add_scaled.default 1#i32 35#i32
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        Valid e ∧ pv e = 1 * pv a * fv b + 35 * pv c * fv d ⦄ := by
  apply spec_mono (mas_spec 1#i32 35#i32 _ _ 1#u32 35#u32 2#u32 2#u32 (by uabs) (by uabs)
    (fun _ => rfl) (fun _ => rfl) bound_fr bound_fr (by simp) (by simp) (by simp) (by simp)
    (by simp)
    a b c d ha hc (by simpa using hb) (by simpa using hd))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  rw [h]
  simp [sg]

/-- `mul_add` on `Plain`: `a * b + c * d`. -/
theorem ma_spec (FB FD : ultrahonk_core.field.Factor A9)
    (hlb : ∀ x, FB.sealedBoundInst.ReprInst.limbs x = ok x)
    (hld : ∀ x, FD.sealedBoundInst.ReprInst.limbs x = ok x) (nb nd : ℕ)
    (hS : 2 * (nb + nd) ≤ 168)
    (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac nb b) (hd : Fac nd d) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement FB FD a b c d ⦃ e =>
        Valid e ∧ pv e = pv a * fv b + pv c * fv d ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add.default
  simp only [hlb, hld, ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldSealedWrap.wrap]
  have hB : value a * value b + value c * value d ≤ 168 * r^2 := by
    have m1 := Nat.mul_le_mul ha.2.le hb.2
    have m2 := Nat.mul_le_mul hc.2.le hd.2
    have m3 := Nat.mul_le_mul_right (r^2) hS
    have : 2 * r * (nb * r) + 2 * r * (nd * r) = 2 * (nb + nd) * r^2 := by ring
    omega
  step with mma_spec a b c d ha.1 hb.1 hc.1 hd.1 hB as ⟨e, he, ee⟩
  exact ⟨he, ee⟩

/-- `pair_7`: `y[7 - p] (u - p) + y[p] (7 - p - u)`. -/
theorem pair7_spec (hP : PointsSpec) (y : Array A9 9#usize) (u : A9) (p : Usize) (hp : p.val ≤ 7)
    (hy : ∀ k < 9, Valid (y.val[k]!)) (hu : Valid u) :
    ultrahonk_core.sumcheck.pair_7 y u p ⦃ e =>
      Valid e ∧ pv e = pair7 (fun k => pv (y.val[k]!)) (fv u) p.val ⦄ := by
  unfold PointsSpec at hP
  unfold ultrahonk_core.sumcheck.pair_7
  step as ⟨i, hi⟩
  step as ⟨p1, hp1⟩
  step with hP as ⟨pts, hpts⟩
  step as ⟨f, hf⟩
  rw [← getElem!_pos] at hp1 hf
  step with fr_sub_lazy u f hu (hf ▸ (hpts _ (by omega)).1) as ⟨d, hd, ed⟩
  step as ⟨p2, hp2⟩
  step as ⟨f1, hf1⟩
  rw [← getElem!_pos] at hp2 hf1
  step with fr_sub_lazy f1 u (hf1 ▸ (hpts _ (by omega)).1) hu as ⟨d1, hd1, ed1⟩
  apply spec_mono (ma_spec _ _ (fun _ => rfl) (fun _ => rfl) 6 6 (by norm_num) p1 d p2 d1
    (hp1 ▸ hy _ (by omega)) (hp2 ▸ hy _ (by omega)) hd hd1)
  rintro e ⟨he, ee⟩
  refine ⟨he, ?_⟩
  rw [ee, ed, ed1, hp1, hp2, hf, hf1, (hpts _ (by omega)).2, (hpts _ (by omega)).2, hi]
  unfold pair7
  push_cast [hp]
  ring

/-- A sum operand is a factor of bound `4`. -/
theorem fac_of_sum {s : A9} (hs : ∀ j < 9, limb s j < 2^30) (hv : value s < 4 * r) : Fac 4 s :=
  ⟨fun j hj => by have := hs j hj; omega, hv.le⟩

/-- `pair_8`: `y[4 + j] (w + j) + y[4 - j] (w - j)`. -/
theorem pair8_spec (hP : PointsSpec) (y : Array A9 9#usize) (w : A9) (j : Usize) (hj : j.val ≤ 4)
    (hy : ∀ k < 9, Valid (y.val[k]!)) (hw : Valid w) :
    ultrahonk_core.sumcheck.pair_8 y w j ⦃ e =>
      Valid e ∧ pv e = pair8 (fun k => pv (y.val[k]!)) (fv w) j.val ⦄ := by
  unfold PointsSpec at hP
  unfold ultrahonk_core.sumcheck.pair_8
  step as ⟨i, hi⟩
  step as ⟨p, hp⟩
  step with hP as ⟨pts, hpts⟩
  step as ⟨f, hf⟩
  rw [← getElem!_pos] at hp hf
  step with fr_add_lazy w f hw (hf ▸ (hpts _ (by omega)).1) as ⟨s, hs, vs, es⟩
  step as ⟨i1, hi1⟩
  step as ⟨p1, hp1⟩
  step as ⟨f1, hf1⟩
  rw [← getElem!_pos] at hp1 hf1
  step with fr_sub_lazy w f1 hw (hf1 ▸ (hpts _ (by omega)).1) as ⟨d, hd, ed⟩
  apply spec_mono (ma_spec _ _ (fun _ => rfl) (fun _ => rfl) 4 6 (by norm_num) p s p1 d
    (hp ▸ hy _ (by omega)) (hp1 ▸ hy _ (by omega)) (fac_of_sum hs vs) hd)
  rintro e ⟨he, ee⟩
  refine ⟨he, ?_⟩
  rw [ee, es, ed, hp, hp1, hf, hf1, (hpts _ (by omega)).2, hi, hi1]
  unfold pair8
  ring

/-- A sum or reduced operand: limbs below `2^30`, value below `4r`. -/
def Lz (a : A9) : Prop := (∀ j < 9, limb a j < 2^30) ∧ value a < 4 * r

/-- A reduced operand is a sum operand. -/
theorem lz_of_valid {a : A9} (ha : Valid a) : Lz a :=
  ⟨fun j hj => by have := ha.1 j hj; omega, by have := ha.2; omega⟩

/-- A sum operand is a factor of bound `6`. -/
theorem fac6_of_lz {a : A9} (ha : Lz a) : Fac 6 a :=
  ⟨fun j hj => by have := ha.1 j hj; omega, by have := ha.2; omega⟩

/-- `mont_mul` of a sum operand `a` and a factor `b` of bound `6`, in the field. -/
theorem mul_lz (a b : A9) (ha : Lz a) (hb : Fac 6 b) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => Valid c ∧ pv c = pv a * fv b ⦄ :=
  mul_spec a b ha.1 hb.1 (by
    have := Nat.mul_le_mul ha.2.le hb.2
    have : 4 * r * (6 * r) = 24 * r^2 := by ring
    omega)

/-- `Fr * Difference`. -/
theorem mul_fd (a b : A9) (ha : Valid a) (hb : Fac 6 b) :
    Shared1Fr.Insts.CoreOpsArithMulShared0DifferenceFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithMulShared0DifferenceFr.mul
  step with mul_lz a b (lz_of_valid ha) hb as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `Fr * Sum`. -/
theorem mul_fs (a b : A9) (ha : Valid a) (hb : Lz b) :
    Shared1Fr.Insts.CoreOpsArithMulShared0SumFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithMulShared0SumFr.mul
  step with mul_lz a b (lz_of_valid ha) (fac6_of_lz hb) as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `Sum * Sum`. -/
theorem mul_ss (a b : A9) (ha : Lz a) (hb : Lz b) :
    Shared1Sum.Insts.CoreOpsArithMulShared0SumFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold Shared1Sum.Insts.CoreOpsArithMulShared0SumFr.mul
  step with mul_lz a b ha (fac6_of_lz hb) as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `&Fr * &Fr`. -/
theorem mul_ff (a b : A9) (ha : Valid a) (hb : Valid b) :
    Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithMulShared0FrFr.mul
  step with mul_lz a b (lz_of_valid ha) (fac6_of_lz (lz_of_valid hb)) as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `Fr * Fr`. -/
theorem mul_ff' (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithMulFrFr.mul a b ⦃ c =>
      Valid c ∧ fv c = fv a * fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithMulFrFr.mul
  step with mul_lz a b (lz_of_valid ha) (fac6_of_lz (lz_of_valid hb)) as ⟨c, hc, e⟩
  exact ⟨hc, fv_of_pv e⟩

/-- `Plain * &Fr`. -/
theorem mul_pf (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Plain.Insts.CoreOpsArithMulShared0FrPlain.mul a b ⦃ c =>
      Valid c ∧ pv c = pv a * fv b ⦄ := by
  unfold ultrahonk_core.field.Plain.Insts.CoreOpsArithMulShared0FrPlain.mul
  step with mul_lz a b (lz_of_valid ha) (fac6_of_lz (lz_of_valid hb)) as ⟨c, hc, e⟩
  exact ⟨hc, e⟩

/-- `Fr::square`. -/
theorem sqr_f (a : A9) (ha : Valid a) :
    ultrahonk_core.field.Fr.square a ⦃ c => Valid c ∧ fv c = fv a * fv a ⦄ := by
  unfold ultrahonk_core.field.Fr.square
  step with Products.mont_sqr_valid a ha as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  unfold fv; rw [cast_mont e]; push_cast; ring

/-- `&Fr - &Fr`. -/
theorem sub_f (a b : A9) (ha : Valid a) (hb : Valid b) :
    Shared1Fr.Insts.CoreOpsArithSubShared0FrFr.sub a b ⦃ c =>
      Valid c ∧ fv c = fv a - fv b ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithSubShared0FrFr.sub
  step with _root_.sub_spec a b ha hb as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold fv; rw [← e']; ring

/-- `&Fr + &Fr`. -/
theorem add_f (a b : A9) (ha : Valid a) (hb : Valid b) :
    Shared1Fr.Insts.CoreOpsArithAddShared0FrFr.add a b ⦃ c =>
      Valid c ∧ fv c = fv a + fv b ⦄ := by
  unfold Shared1Fr.Insts.CoreOpsArithAddShared0FrFr.add
  step with _root_.add_spec a b ha hb as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold fv; rw [e']; ring

/-- `&Plain + &Plain`. -/
theorem add_p (a b : A9) (ha : Valid a) (hb : Valid b) :
    Shared1Plain.Insts.CoreOpsArithAddShared0PlainPlain.add a b ⦃ c =>
      Valid c ∧ pv c = pv a + pv b ⦄ := by
  unfold Shared1Plain.Insts.CoreOpsArithAddShared0PlainPlain.add
  step with _root_.add_spec a b ha hb as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold pv; rw [e']

/-- `Fr::ONE` is reduced and holds one. -/
theorem one_spec : Valid ultrahonk_core.field.Fr.ONE ∧ fv ultrahonk_core.field.Fr.ONE = 1 := by
  unfold ultrahonk_core.field.Fr.ONE
  refine ⟨⟨Products.limbs29_R, ?_⟩, ?_⟩
  · rw [Products.value_R]; have := Claims.lt_r_of_mod (2^261); omega
  · unfold fv; rw [Products.value_R]; push_cast [ZMod.natCast_mod]
    exact mul_inv_cancel₀ rm_ne

/-- `optNext8` with its intermediate values named. -/
theorem opt8_eq (Y : ℕ → F) (U v q1 q2 q3 q01 q23 : F) (hv : v = U * (U - 7)) (h1 : q1 = v + 6)
    (h2 : q2 = v + 10) (h3 : q3 = v + 12) (h01 : q01 = v * q1) (h23 : q23 = q2 * q3) :
    optNext8 Y U = if q01 = 0 ∨ q23 = 0 then none else
      some ((1 * (1 * pair7 Y U 0 * q1 + (-7) * pair7 Y U 1 * v) * q23
        + 7 * (3 * pair7 Y U 2 * q3 + (-5) * pair7 Y U 3 * q2) * q01) * (5040 : F)⁻¹) := by
  subst_vars; rfl

/-- `optNext9` with its intermediate values named. -/
theorem opt9_eq (Y : ℕ → F) (U w v q1 q2 q3 q4 q12 q34 all : F) (hw : w = U - 4)
    (hv : v = w * w) (h1 : q1 = v + (-1)) (h2 : q2 = v + (-4)) (h3 : q3 = v + (-9))
    (h4 : q4 = v + (-16)) (h12 : q12 = q1 * q2) (h34 : q34 = q3 * q4) (ha : all = q12 * q34) :
    optNext9 Y U = if w = 0 ∨ all = 0 then none else
      some ((1 * (28 * ((-2) * pair8 Y w 1 * q2 + 1 * pair8 Y w 2 * q1) * q34
        + 1 * ((-8) * pair8 Y w 3 * q4 + 1 * pair8 Y w 4 * q3) * q12) * w
        + 35 * (Y 4 + Y 4) * all) * (40320 : F)⁻¹) := by
  subst_vars; rfl

end Sumcheck.Round

namespace Sumcheck

open Round

/-- `partially_evaluate_pow` computes `pow (1 + u (gate - 1))`. -/
theorem core_pow_spec (g p u : Array U32 9#usize) (hg : Valid g) (hp : Valid p) (hu : Valid u) :
    ultrahonk_core.sumcheck.partially_evaluate_pow g p u ⦃ z =>
      Valid z ∧ fv z = powNext (fv g) (fv p) (fv u) ⦄ := by
  obtain ⟨h1, e1⟩ := one_spec
  unfold ultrahonk_core.sumcheck.partially_evaluate_pow
  step with sub_f g _ hg h1 as ⟨f, hf, ef⟩
  step with mul_ff u f hu hf as ⟨f1, hf1, ef1⟩
  step with add_f _ f1 h1 hf1 as ⟨f2, hf2, ef2⟩
  apply spec_mono (mul_ff' p f2 hp hf2)
  rintro z ⟨hz, ez⟩
  refine ⟨hz, ?_⟩
  rw [ez, ef2, ef1, ef, e1]
  rfl

/-- `next_target_sum` computes `optNext8`, and its result is reduced. -/
theorem core_next_target_sum_spec (hP : PointsSpec) (hO : PairOffsetsSpec)
    (hI : InvFactorial7Spec) (y : Array (Array U32 9#usize) 9#usize) (u : Array U32 9#usize)
    (hy : ∀ k < 9, Valid (y.val[k]!)) (hu : Valid u) :
    ultrahonk_core.sumcheck.next_target_sum y u ⦃ res => (∀ p, res = some p → Valid p) ∧
      res.map pv = optNext8 (fun k => pv (y.val[k]!)) (fv u) ⦄ := by
  have hP' := hP
  unfold PointsSpec at hP'
  unfold PairOffsetsSpec at hO
  unfold InvFactorial7Spec at hI
  unfold ultrahonk_core.sumcheck.next_target_sum
  step with hP' as ⟨pts, hpts⟩
  step as ⟨f, hf⟩
  rw [← getElem!_pos] at hf
  obtain ⟨vf, ef⟩ := hf ▸ hpts 7 (by norm_num)
  step with fr_sub_lazy u f hu vf as ⟨d, hd, ed⟩
  step with mul_fd u d hu hd as ⟨v, hv, ev⟩
  step with hO as ⟨offs, hoffs⟩
  step as ⟨f1, hf1⟩
  rw [← getElem!_pos] at hf1
  obtain ⟨vf1, ef1⟩ := hf1 ▸ hoffs 0 (by norm_num)
  step with fr_add_lazy v f1 hv vf1 as ⟨q1, hq1, vq1, eq1⟩
  step as ⟨f2, hf2⟩
  rw [← getElem!_pos] at hf2
  obtain ⟨vf2, ef2⟩ := hf2 ▸ hoffs 1 (by norm_num)
  step with fr_add_lazy v f2 hv vf2 as ⟨q2, hq2, vq2, eq2⟩
  step as ⟨f3, hf3⟩
  rw [← getElem!_pos] at hf3
  obtain ⟨vf3, ef3⟩ := hf3 ▸ hoffs 2 (by norm_num)
  step with fr_add_lazy v f3 hv vf3 as ⟨q3, hq3, vq3, eq3⟩
  step with mul_fs v q1 hv ⟨hq1, vq1⟩ as ⟨q01, h01, e01⟩
  step with mul_ss q2 q3 ⟨hq2, vq2⟩ ⟨hq3, vq3⟩ as ⟨q23, h23, e23⟩
  rw [opt8_eq _ _ (fv v) (fv q1) (fv q2) (fv q3) (fv q01) (fv q23)
    (by rw [ev, ed, ef]; norm_num) (by rw [eq1, ef1]; norm_num) (by rw [eq2, ef2]; norm_num)
    (by rw [eq3, ef3]; norm_num) e01 e23]
  step with fr_is_zero q01 h01 as ⟨b, hb⟩
  split
  · exact (WP.spec_ok _).mpr ⟨by simp, by simp [hb.mp ‹_›]⟩
  step with fr_is_zero q23 h23 as ⟨b1, hb1⟩
  split
  · exact (WP.spec_ok _).mpr ⟨by simp, by simp [hb1.mp ‹_›]⟩
  rename_i n0 n1
  step with pair7_spec hP y u 0#usize (by simp) hy hu as ⟨p, hp, ep⟩
  step with pair7_spec hP y u 1#usize (by simp) hy hu as ⟨p1, hp1, ep1⟩
  step with mas_1_m7 p q1 p1 v hp hp1 (fac_of_sum hq1 vq1) (fac_of_valid hv)
    as ⟨s01, hs01, es01⟩
  step with pair7_spec hP y u 2#usize (by simp) hy hu as ⟨p2, hp2, ep2⟩
  step with pair7_spec hP y u 3#usize (by simp) hy hu as ⟨p3, hp3, ep3⟩
  step with mas_3_m5 p2 q3 p3 q2 hp2 hp3 (fac_of_sum hq3 vq3) (fac_of_sum hq2 vq2)
    as ⟨s23, hs23, es23⟩
  step with mas_1_7 s01 q23 s23 q01 hs01 hs23 (fac_of_valid h23) (fac_of_valid h01)
    as ⟨p4, hp4, ep4⟩
  step with hI as ⟨f4, hf4, ef4⟩
  step with mul_pf p4 f4 hp4 hf4 as ⟨p5, hp5, ep5⟩
  refine ⟨fun x hx => by cases hx; exact hp5, ?_⟩
  have hc : ¬(fv q01 = 0 ∨ fv q23 = 0) := by rw [← hb, ← hb1]; simp [n0, n1]
  simp only [hc, ↓reduceIte, Option.map_some]
  rw [ep5, ep4, es01, es23, ep, ep1, ep2, ep3, ef4]

/-- `next_target_sum_zk` computes `optNext9`, and its result is reduced. -/
theorem core_next_target_sum_zk_spec (hP : PointsSpec) (hM : MinusSquaresSpec)
    (hI : InvFactorial8Spec) (y : Array (Array U32 9#usize) 9#usize) (u : Array U32 9#usize)
    (hy : ∀ k < 9, Valid (y.val[k]!)) (hu : Valid u) :
    ultrahonk_core.sumcheck.next_target_sum_zk y u ⦃ res => (∀ p, res = some p → Valid p) ∧
      res.map pv = optNext9 (fun k => pv (y.val[k]!)) (fv u) ⦄ := by
  have hP' := hP
  unfold PointsSpec at hP'
  unfold MinusSquaresSpec at hM
  unfold InvFactorial8Spec at hI
  unfold ultrahonk_core.sumcheck.next_target_sum_zk
  step with hP' as ⟨pts, hpts⟩
  step as ⟨f, hf⟩
  rw [← getElem!_pos] at hf
  obtain ⟨vf, ef⟩ := hf ▸ hpts 4 (by norm_num)
  step with sub_f u f hu vf as ⟨w, hw, ew⟩
  step with sqr_f w hw as ⟨v, hv, ev⟩
  step with hM as ⟨ms, hms⟩
  step as ⟨f1, hf1⟩
  rw [← getElem!_pos] at hf1
  obtain ⟨vf1, ef1⟩ := hf1 ▸ hms 0 (by norm_num)
  step with fr_add_lazy v f1 hv vf1 as ⟨q1, hq1, vq1, eq1⟩
  step as ⟨f2, hf2⟩
  rw [← getElem!_pos] at hf2
  obtain ⟨vf2, ef2⟩ := hf2 ▸ hms 1 (by norm_num)
  step with fr_add_lazy v f2 hv vf2 as ⟨q2, hq2, vq2, eq2⟩
  step as ⟨f3, hf3⟩
  rw [← getElem!_pos] at hf3
  obtain ⟨vf3, ef3⟩ := hf3 ▸ hms 2 (by norm_num)
  step with fr_add_lazy v f3 hv vf3 as ⟨q3, hq3, vq3, eq3⟩
  step as ⟨f4, hf4⟩
  rw [← getElem!_pos] at hf4
  obtain ⟨vf4, ef4⟩ := hf4 ▸ hms 3 (by norm_num)
  step with fr_add_lazy v f4 hv vf4 as ⟨q4, hq4, vq4, eq4⟩
  step with mul_ss q1 q2 ⟨hq1, vq1⟩ ⟨hq2, vq2⟩ as ⟨q12, h12, e12⟩
  step with mul_ss q3 q4 ⟨hq3, vq3⟩ ⟨hq4, vq4⟩ as ⟨q34, h34, e34⟩
  step with mul_ff q12 q34 h12 h34 as ⟨all, hall, eall⟩
  rw [opt9_eq _ _ (fv w) (fv v) (fv q1) (fv q2) (fv q3) (fv q4) (fv q12) (fv q34) (fv all)
    (by rw [ew, ef]; norm_num) ev (by rw [eq1, ef1]; norm_num) (by rw [eq2, ef2]; norm_num)
    (by rw [eq3, ef3]; norm_num) (by rw [eq4, ef4]; norm_num) e12 e34 eall]
  step with fr_is_zero w hw as ⟨b, hb⟩
  split
  · exact (WP.spec_ok _).mpr ⟨by simp, by simp [hb.mp ‹_›]⟩
  step with fr_is_zero all hall as ⟨b1, hb1⟩
  split
  · exact (WP.spec_ok _).mpr ⟨by simp, by simp [hb1.mp ‹_›]⟩
  rename_i n0 n1
  step with pair8_spec hP y w 1#usize (by simp) hy hw as ⟨p, hp, ep⟩
  step with pair8_spec hP y w 2#usize (by simp) hy hw as ⟨p1, hp1, ep1⟩
  step with mas_m2_1 p q2 p1 q1 hp hp1 (fac_of_sum hq2 vq2) (fac_of_sum hq1 vq1)
    as ⟨s12, hs12, es12⟩
  step with pair8_spec hP y w 3#usize (by simp) hy hw as ⟨p2, hp2, ep2⟩
  step with pair8_spec hP y w 4#usize (by simp) hy hw as ⟨p3, hp3, ep3⟩
  step with mas_m8_1 p2 q4 p3 q3 hp2 hp3 (fac_of_sum hq4 vq4) (fac_of_sum hq3 vq3)
    as ⟨s34, hs34, es34⟩
  step with mas_28_1 s12 q34 s34 q12 hs12 hs34 (fac_of_valid h34) (fac_of_valid h12)
    as ⟨odd, hodd, eodd⟩
  step as ⟨y4, hy4⟩
  rw [← getElem!_pos] at hy4
  have vy4 : Valid y4 := hy4 ▸ hy 4 (by norm_num)
  step with add_p y4 y4 vy4 vy4 as ⟨centre, hcen, ecen⟩
  step with mas_1_35 odd w centre all hodd hcen (fac_of_valid hw) (fac_of_valid hall)
    as ⟨p5, hp5, ep5⟩
  step with hI as ⟨f5, hf5, ef5⟩
  step with mul_pf p5 f5 hp5 hf5 as ⟨p6, hp6, ep6⟩
  refine ⟨fun x hx => by cases hx; exact hp6, ?_⟩
  have hc : ¬(fv w = 0 ∨ fv all = 0) := by rw [← hb, ← hb1]; simp [n0, n1]
  simp only [hc, ↓reduceIte, Option.map_some]
  rw [ep6, ep5, eodd, es12, es34, ep, ep1, ep2, ep3, ecen, hy4, ef5]

end Sumcheck
