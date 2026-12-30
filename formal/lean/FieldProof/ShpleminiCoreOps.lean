import FieldProof.ShpleminiDefs
import FieldProof.RelCoreOps
import FieldProof.SumcheckLoopCore
import FieldProof.PublicInputsCore
/-! Field specs of the `Plain` operations, array writes and `Fr::dot_slices` that
`ultrahonk_core::shplemini` uses. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini.Core
open Sumcheck Sumcheck.Round Rel.Core

/-- A reduced `Plain` holding `x`. -/
def PV (a : A9) (x : F) : Prop := Valid a ∧ pv a = x

theorem FV.of_eq {a : A9} {x y : F} (h : FV a x) (e : x = y) : FV a y := e ▸ h
theorem PV.of_eq {a : A9} {x y : F} (h : PV a x) (e : x = y) : PV a y := e ▸ h

/-- Entry `k` after a write at `i`. -/
theorem set_get {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (k : ℕ)
    (h : i.val < n.val) : (a.set i x).val[k]! = if k = i.val then x else a.val[k]! := by
  by_cases e : k = i.val
  · subst e; simp [h]
  · have := Array.getElem!_Nat_set_ne a i k x (by omega)
    rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
    rw [this, ite_eq_right e]

/-- A write below the length, as an equation. -/
theorem update_ok {α : Type} {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : Array.update a i x = ok (a.set i x) := by
  have hl : i.val < a.val.length := by simpa using h
  simp only [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl]
  rfl

/-- `mont_mul` of a reduced value and a reduced `Fr`, as a `Plain`. -/
theorem mm_pf (a b : A9) (x y : F) (ha : PV a x) (hb : FV b y) :
    ultrahonk_core.field.mont.mont_mul a b ⦃ c => PV c (x * y) ⦄ :=
  spec_mono (mul_lz a b (lz_of_valid ha.1) (fac6_of_lz (lz_of_valid hb.1)))
    fun c ⟨hc, e⟩ => ⟨hc, by rw [e, ha.2, hb.2]⟩

@[step] theorem pmul_s (a b : A9) (x y : F) (ha : PV a x) (hb : FV b y) :
    Shared1Plain.Insts.CoreOpsArithMulShared0FrPlain.mul a b ⦃ c => PV c (x * y) ⦄ := by
  unfold Shared1Plain.Insts.CoreOpsArithMulShared0FrPlain.mul
  step with mm_pf a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem pmul_o (a b : A9) (x y : F) (ha : PV a x) (hb : FV b y) :
    ultrahonk_core.field.Plain.Insts.CoreOpsArithMulShared0FrPlain.mul a b
      ⦃ c => PV c (x * y) ⦄ := by
  unfold ultrahonk_core.field.Plain.Insts.CoreOpsArithMulShared0FrPlain.mul
  step with mm_pf a b x y ha hb as ⟨c, hc⟩; exact hc

theorem mp_add (a b : A9) (x y : F) (ha : PV a x) (hb : PV b y) :
    ultrahonk_core.field.mont.add a b ⦃ c => PV c (x + y) ⦄ := by
  step with _root_.add_spec a b ha.1 hb.1 as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  rw [← ha.2, ← hb.2]; unfold pv; rw [e']

theorem mp_sub (a b : A9) (x y : F) (ha : PV a x) (hb : PV b y) :
    ultrahonk_core.field.mont.sub a b ⦃ c => PV c (x - y) ⦄ := by
  step with _root_.sub_spec a b ha.1 hb.1 as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  rw [← ha.2, ← hb.2]; unfold pv; rw [← e']; ring

@[step] theorem padd_s (a b : A9) (x y : F) (ha : PV a x) (hb : PV b y) :
    Shared1Plain.Insts.CoreOpsArithAddShared0PlainPlain.add a b ⦃ c => PV c (x + y) ⦄ := by
  unfold Shared1Plain.Insts.CoreOpsArithAddShared0PlainPlain.add
  step with mp_add a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem padd_o (a b : A9) (x y : F) (ha : PV a x) (hb : PV b y) :
    ultrahonk_core.field.Plain.Insts.CoreOpsArithAddShared0PlainPlain.add a b
      ⦃ c => PV c (x + y) ⦄ := by
  unfold ultrahonk_core.field.Plain.Insts.CoreOpsArithAddShared0PlainPlain.add
  step with mp_add a b x y ha hb as ⟨c, hc⟩; exact hc

@[step] theorem psub_o (a b : A9) (x y : F) (ha : PV a x) (hb : PV b y) :
    ultrahonk_core.field.Plain.Insts.CoreOpsArithSubShared0PlainPlain.sub a b
      ⦃ c => PV c (x - y) ⦄ := by
  unfold ultrahonk_core.field.Plain.Insts.CoreOpsArithSubShared0PlainPlain.sub
  step with mp_sub a b x y ha hb as ⟨c, hc⟩; exact hc

/-- `Plain::ZERO` holds `0`. -/
theorem pzero_v : PV ultrahonk_core.field.Plain.ZERO 0 := Sumcheck.Loop.plain_zero_spec

@[step] theorem pneg_v (a : A9) (x : F) (ha : PV a x) :
    Shared0Plain.Insts.CoreOpsArithNegPlain.neg a ⦃ c => PV c (-x) ⦄ := by
  unfold Shared0Plain.Insts.CoreOpsArithNegPlain.neg
  have h0 : PV ultrahonk_core.field.mont.ZERO 0 := by
    have := pzero_v
    unfold ultrahonk_core.field.Plain.ZERO at this
    exact this
  step with mp_sub _ a 0 x h0 ha as ⟨c, hc⟩
  exact PV.of_eq hc (by ring)

@[step] theorem fneg_v (a : A9) (x : F) (ha : FV a x) :
    Shared0Fr.Insts.CoreOpsArithNegFr.neg a ⦃ c => FV c (-x) ⦄ := by
  unfold Shared0Fr.Insts.CoreOpsArithNegFr.neg
  step with sub_os _ a 0 x zero_v ha as ⟨c, hc⟩
  exact FV.of_eq hc (by ring)

@[step] theorem to_plain_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.to_plain a ⦃ c => PV c x ⦄ :=
  spec_mono (Sumcheck.Loop.to_plain_spec a ha.1) fun c ⟨hc, e⟩ => ⟨hc, by rw [e, ha.2]⟩

/-- `Plain::ONE` holds `1`. -/
@[step] theorem pone_v : ultrahonk_core.field.Plain.ONE ⦃ c => PV c 1 ⦄ := by
  unfold ultrahonk_core.field.Plain.ONE
  step with Sumcheck.small_spec 1#u64 as ⟨c, hc, e⟩
  refine ⟨⟨hc, by rw [e]; unfold r; simp⟩, ?_⟩
  unfold pv; rw [e]; simp

@[step] theorem pclone_v (a : A9) :
    ultrahonk_core.field.Plain.Insts.CoreCloneClone.clone a ⦃ c => c = a ⦄ := by
  unfold ultrahonk_core.field.Plain.Insts.CoreCloneClone.clone
  step with core.array.CloneArray.clone_spec core.clone.CloneU32 a (fun x _ => rfl) as ⟨c, hc⟩
  exact hc.symm

/-- `Plain::mul_add` with reduced `Fr` factors. -/
@[step] theorem pma_v (a b c d : A9) (x y z w : F) (ha : PV a x) (hb : FV b y) (hc : PV c z)
    (hd : FV d w) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        PV e (x * y + z * w) ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add.default
  simp only [ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Plain.Insts.Ultrahonk_coreFieldSealedWrap.wrap,
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedRepr.limbs]
  have fb := fac_of_valid hb.1
  have fd := fac_of_valid hd.1
  have hB : value a * value b + value c * value d ≤ 168 * r^2 := by
    have m1 := Nat.mul_le_mul ha.1.2.le fb.2
    have m2 := Nat.mul_le_mul hc.1.2.le fd.2
    have : 2 * r * (2 * r) + 2 * r * (2 * r) = 8 * r^2 := by ring
    omega
  step with mma_spec a b c d ha.1.1 fb.1 hc.1.1 fd.1 hB as ⟨e, he, ee⟩
  exact ⟨he, by rw [ee, ha.2, hb.2, hc.2, hd.2]⟩

/-- `Fr::mul_add` with a sum and a difference as factors. -/
theorem fma_sd_v (a b c d : A9) (x y z w : F) (ha : FV a x) (hb : SV b y) (hc : FV c z)
    (hd : DV d w) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Sum.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Difference.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        FV e (x * y + z * w) ⦄ :=
  ma_gen _ _ (fun _ => rfl) (fun _ => rfl) 4 6 (by norm_num) a b c d x y z w ha hc
    (fac_of_sum hb.1.1 hb.1.2) hd.1 hb.2 hd.2

/-- The zero test of an `Fr`. -/
theorem fzero_v (a : A9) (x : F) (ha : FV a x) :
    ultrahonk_core.field.Fr.is_zero a ⦃ z => (z = true ↔ x = 0) ⦄ :=
  spec_mono (fr_is_zero a ha.1) fun z hz => by rw [hz, ha.2]

/-- The zero test of a `Plain`. -/
theorem pzero_test_v (a : A9) (x : F) (ha : PV a x) :
    ultrahonk_core.field.Plain.is_zero a ⦃ z => (z = true ↔ x = 0) ⦄ := by
  unfold ultrahonk_core.field.Plain.is_zero
  apply spec_mono (_root_.is_zero_spec a ha.1)
  intro z hz
  rw [hz, ← ha.2, cast_zero_iff]; rfl

theorem w64_val (x k : ℕ) : (w64 x k).val = x / 2 ^ (64 * k) % 2 ^ 64 := by
  unfold w64; rfl

/-- `Plain::to_words` gives the host words of the held element. -/
theorem to_words_v (a : A9) (x : F) (ha : PV a x) :
    ultrahonk_core.field.Plain.to_words a ⦃ w => w = wordsOf x ⦄ := by
  unfold ultrahonk_core.field.Plain.to_words
  step with canonical_spec a ha.1 as ⟨c, hc, hcv⟩
  have hlt : value c < 2^256 := by
    rw [hcv]; have := Claims.lt_r_of_mod (value a); have := Library.r_lt; omega
  apply spec_mono (to_words_spec c hc hlt)
  intro w hw
  have hx : value c = x.val := by
    rw [hcv, ← ha.2]; unfold pv; rw [ZMod.val_natCast]
  rw [hx] at hw
  obtain ⟨w0, w1, w2, w3, hl⟩ := List.length_eq_four.mp (show w.val.length = 4 by simp)
  have e : w0.val + w1.val * 2^64 + w2.val * 2^128 + w3.val * 2^192 = x.val := by
    rw [← hw, hl]; simp [Finset.sum_range_succ]
  have b0 : w0.val < 2^64 := by scalar_tac
  have b1 : w1.val < 2^64 := by scalar_tac
  have b2 : w2.val < 2^64 := by scalar_tac
  have b3 : w3.val < 2^64 := by scalar_tac
  have c0 : w0 = w64 x.val 0 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c1 : w1 = w64 x.val 1 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c2 : w2 = w64 x.val 2 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c3 : w3 = w64 x.val 3 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  apply Std.Array.ext
  rw [hl, c0, c1, c2, c3]; rfl

/-! ### `Fr::dot_slices` -/

theorem dots_loop_v (a b : Slice A9) (hab : a.val.length = b.val.length)
    (h42 : a.val.length ≤ 42) (la lb : Array A9 42#usize) :
    ultrahonk_core.field.Fr.dot_slices_loop a b la lb 0#usize ⦃ r =>
      ∀ k < a.val.length, r.1.val[k]! = a.val[k]! ∧ r.2.val[k]! = b.val[k]! ⦄ := by
  unfold ultrahonk_core.field.Fr.dot_slices_loop
  apply loop.spec_decr_nat (measure := fun s => a.val.length - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ a.val.length ∧
      ∀ k < s.2.2.val, s.1.val[k]! = a.val[k]! ∧ s.2.1.val[k]! = b.val[k]!)
  · rintro ⟨x, y, i⟩ ⟨hi, hxy⟩
    unfold ultrahonk_core.field.Fr.dot_slices_loop.body
    dsimp only at hi hxy ⊢
    split
    · rename_i hlt
      have hiK : i.val < a.val.length := by simpa using hlt
      step as ⟨fa, hfa⟩
      rw [update_ok x i fa (by scalar_tac)]; simp only [bind_ok]
      step as ⟨fb, hfb⟩
      rw [update_ok y i fb (by scalar_tac)]; simp only [bind_ok]
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [set_get x i fa k (by scalar_tac), set_get y i fb k (by scalar_tac)]
      by_cases e : k = i.val
      · subst e
        rw [ite_eq_left rfl, ite_eq_left rfl, hfa, hfb, getElem!_pos a.val i.val hiK,
          getElem!_pos b.val i.val (by omega)]
        exact ⟨rfl, rfl⟩
      · rw [ite_eq_right e, ite_eq_right e]; exact hxy k (by omega)
    · rename_i hge
      have : i.val = a.val.length := by simp at hge; omega
      simp only [spec_ok]
      rw [this] at hxy; exact hxy
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- A prefix `..m` of an array. -/
theorem prefix_v {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (m : Usize)
    (h : m.val ≤ n.val) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := m } a.to_slice ⦃ s =>
        s.val.length = m.val ∧ s.val = a.val.take m.val ∧
          ∀ k < m.val, s.val[k]! = a.val[k]! ⦄ := by
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  have e : s.val = a.val.take m.val := by
    rw [hs]; simp [Array.val_to_slice, List.slice]
  have hl : s.val.length = m.val := by rw [e]; simp; omega
  refine ⟨hl, e, fun k hk => ?_⟩
  rw [getElem!_pos s.val k (by omega), getElem!_pos a.val k (by simp; omega)]
  simp only [e, List.getElem_take]

/-- The range `lo..hi` of an array. -/
theorem range_v {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (lo hi : Usize)
    (h : lo.val ≤ hi.val) (hn : hi.val ≤ n.val) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := lo, «end» := hi } a.to_slice ⦃ s =>
        s.val.length = hi.val - lo.val ∧
          ∀ k < hi.val - lo.val, s.val[k]! = a.val[lo.val + k]! ⦄ := by
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  have e : s.val = (a.val.drop lo.val).take (hi.val - lo.val) := by
    rw [hs]; simp [Array.val_to_slice, List.slice]
  have hl : s.val.length = hi.val - lo.val := hsl
  refine ⟨hl, fun k hk => ?_⟩
  rw [getElem!_pos s.val k (by omega), getElem!_pos a.val (lo.val + k) (by simp; omega)]
  simp only [e, List.getElem_drop, List.getElem_take]

/-- `Fr::dot_slices` of reduced operands: the sum of the products, at most 42 terms. -/
theorem dots_v (a b : Slice A9) (X Y : ℕ → F) (hab : a.val.length = b.val.length)
    (h42 : a.val.length ≤ 42) (ha : ∀ k < a.val.length, FV (a.val[k]!) (X k))
    (hb : ∀ k < a.val.length, FV (b.val[k]!) (Y k)) :
    ultrahonk_core.field.Fr.dot_slices a b ⦃ c =>
      FV c (∑ k ∈ Finset.range a.val.length, X k * Y k) ⦄ := by
  unfold ultrahonk_core.field.Fr.dot_slices
  dsimp only
  apply spec_bind (Claims.massert_ok _ (UScalar.eq_of_val_eq (by simp [hab]))); intro _ _
  apply spec_bind (Claims.massert_ok _ (by
    unfold ultrahonk_core.field.mont.MAX_TERMS; scalar_tac)); intro _ _
  apply spec_bind (dots_loop_v a b hab h42 _ _)
  rintro ⟨la, lb⟩ hl
  dsimp only at hl ⊢
  simp only [Array.index_SliceIndexRangeToUsizeSlice]
  have hlen : (Slice.len a).val = a.val.length := by simp
  step with prefix_v la (Slice.len a) (by rw [hlen]; exact h42) as ⟨s, hsl, _, hs⟩
  step with prefix_v lb (Slice.len a) (by rw [hlen]; exact h42) as ⟨s1, hs1l, _, hs1⟩
  rw [hlen] at hsl hs hs1l hs1
  have hva : ∀ k < a.val.length, s.val[k]! = a.val[k]! := fun k hk => by
    rw [hs k hk, (hl k hk).1]
  have hvb : ∀ k < a.val.length, s1.val[k]! = b.val[k]! := fun k hk => by
    rw [hs1 k hk, (hl k hk).2]
  apply spec_bind (Claims.sop_spec s s1 (by rw [hsl, hs1l]) (by rw [hsl]; exact h42)
    (fun k hk => by
      rw [hsl] at hk; rw [hva k hk, hvb k hk]; exact ⟨(ha k hk).1, (hb k hk).1⟩))
  rintro c ⟨hc, e⟩
  simp only [spec_ok]
  refine ⟨hc, ?_⟩
  rw [hsl] at e
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  unfold Claims.S at e'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at e'
  have hS : ∀ k ∈ Finset.range a.val.length, X k * Y k
      = ((value (s.val[k]!) : F) * (value (s1.val[k]!) : F)) * (Rm⁻¹ * Rm⁻¹) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hva k hk', hvb k hk', ← (ha k hk').2, ← (hb k hk').2]
    unfold fv; ring
  rw [Finset.sum_congr rfl hS, ← Finset.sum_mul, ← e']
  unfold fv
  rw [show (2 : F) ^ 261 = Rm from rfl]
  field_simp [rm_ne]

/-- The clone instance of `HostLog`'s points. -/
abbrev CI := host_log.Bytes64.Insts.CoreCloneClone

/-- `put` writes the point. -/
theorem put_ok (out : Array Point 67#usize) (i : Usize) (p : Point) (h : i.val < 67) :
    ultrahonk_core.shplemini.put CI out i p = ok (out.set i p) := by
  unfold ultrahonk_core.shplemini.put
  simp only [host_log.Bytes64.Insts.CoreCloneClone.clone, bind_ok]
  exact update_ok out i p (by simpa using h)

end Shplemini.Core
