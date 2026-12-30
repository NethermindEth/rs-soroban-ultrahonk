import FieldProof.RelCoreBase
/-! Field specs of the helpers of `ultrahonk_core::relations`: entity and alpha reads, `Fr::dot`,
the `Element` defaults on `Fr`, and the constants. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel.Core
open Sumcheck Sumcheck.Round

/-- `p` holds `P k` at every entry `k < n`. -/
def AV {n : Usize} (p : Array A9 n) (P : ℕ → F) : Prop := ∀ k < n.val, FV (p.val[k]!) (P k)

/-- The position of a wire in bb's entity order. `index_v` shows it is the discriminant. -/
def widx : ultrahonk_core.types.Wire → ℕ
  | .Sigma1 => 0
  | .Sigma2 => 1
  | .Sigma3 => 2
  | .Sigma4 => 3
  | .Id1 => 4
  | .Id2 => 5
  | .Id3 => 6
  | .Id4 => 7
  | .LagrangeFirst => 8
  | .LagrangeLast => 9
  | .QLookup => 10
  | .Table1 => 11
  | .Table2 => 12
  | .Table3 => 13
  | .Table4 => 14
  | .Qm => 15
  | .Qr => 16
  | .Qo => 17
  | .Qc => 18
  | .Ql => 19
  | .Q4 => 20
  | .QArith => 21
  | .QRange => 22
  | .QElliptic => 23
  | .QMemory => 24
  | .QNnf => 25
  | .QPoseidon2External => 26
  | .QPoseidon2Internal => 27
  | .Wl => 28
  | .Wr => 29
  | .Wo => 30
  | .W4 => 31
  | .ZPerm => 32
  | .LookupInverses => 33
  | .LookupReadCounts => 34
  | .LookupReadTags => 35
  | .WlShift => 36
  | .WrShift => 37
  | .WoShift => 38
  | .W4Shift => 39
  | .ZPermShift => 40

theorem index_v (w : ultrahonk_core.types.Wire) :
    ultrahonk_core.types.Wire.index w ⦃ i => i.val = widx w ∧ widx w < 41 ⦄ := by
  unfold ultrahonk_core.types.Wire.index
  rcases System.Platform.numBits_eq with h | h <;>
  cases w <;> simp [widx, ultrahonk_core.types.Wire.read_discriminant, h]

/-- An in-bounds read of an array. -/
theorem index_ok' {α : Type} [Inhabited α] {n : Usize} (p : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize p i = ok (p.val[i.val]!) := by
  have hl : i.val < p.val.length := by simpa using h
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    getElem!_pos p.val i.val hl]

@[step] theorem at_v (p : Array A9 41#usize) (P : ℕ → F) (hp : AV p P)
    (w : ultrahonk_core.types.Wire) :
    ultrahonk_core.relations.at p w ⦃ x => FV x (P (widx w)) ⦄ := by
  unfold ultrahonk_core.relations.at
  step with index_v w as ⟨i, hi, hw⟩
  step as ⟨x, hx2⟩
  rw [hx2, ← getElem!_pos p.val i.val (by scalar_tac), hi]; exact hp _ hw

@[step] theorem get_v (p : Array A9 41#usize) (P : ℕ → F) (hp : AV p P)
    (w : ultrahonk_core.types.Wire) :
    ultrahonk_core.relations.get p w ⦃ x => FV x (P (widx w)) ⦄ := by
  unfold ultrahonk_core.relations.get
  step with index_v w as ⟨i, hi, hw⟩
  step as ⟨x, hx2⟩
  rw [hx2, ← getElem!_pos p.val i.val (by scalar_tac), hi]; exact clone_v _ _ (hp _ hw)

@[step] theorem alpha_v (al : Array A9 30#usize) (A : ℕ → F) (ha : AV al A) (j : Usize)
    (h1 : 1 ≤ j.val) (h30 : j.val ≤ 30) :
    ultrahonk_core.relations.alpha al j ⦃ x => FV x (A (j.val - 1)) ⦄ := by
  unfold ultrahonk_core.relations.alpha
  step as ⟨i, hi⟩
  step as ⟨x, hx2⟩
  rw [hx2, ← getElem!_pos al.val i.val (by scalar_tac)]
  have : i.val = j.val - 1 := by scalar_tac
  rw [this]; exact ha _ (by simp; omega)

/-! `Fr::dot`. -/

theorem dot_loop_v {K : Usize} (a b : Array A9 K) (la lb : Array A9 K) :
    ultrahonk_core.field.Fr.dot_loop a b la lb 0#usize ⦃ r =>
      ∀ k < K.val, r.1.val[k]! = a.val[k]! ∧ r.2.val[k]! = b.val[k]! ⦄ := by
  unfold ultrahonk_core.field.Fr.dot_loop
  apply loop.spec_decr_nat (measure := fun s => K.val - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ K.val ∧
      ∀ k < s.2.2.val, s.1.val[k]! = a.val[k]! ∧ s.2.1.val[k]! = b.val[k]!)
  · rintro ⟨x, y, i⟩ ⟨hi, hxy⟩
    unfold ultrahonk_core.field.Fr.dot_loop.body
    dsimp only at hi hxy ⊢
    split
    · have hiK : i.val < K.val := by scalar_tac
      step as ⟨fa, hfa2⟩
      step as ⟨x1, hx1⟩
      step as ⟨fb, hfb2⟩
      step as ⟨y1, hy1⟩
      rw [← getElem!_pos a.val i.val (by scalar_tac)] at hfa2
      rw [← getElem!_pos b.val i.val (by scalar_tac)] at hfb2
      subst hfa2 hfb2
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      rw [hx1, hy1]
      by_cases e : k = i.val
      · subst e; simp [hiK]
      · have hk' : k < i.val := by scalar_tac
        have e1 := Array.getElem!_Nat_set_ne x i k (a.val[i.val]!) (by omega)
        have e2 := Array.getElem!_Nat_set_ne y i k (b.val[i.val]!) (by omega)
        rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at e1 e2
        rw [e1, e2]; exact hxy k hk'
    · have : i.val = K.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hxy; exact hxy
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `Fr::dot` of reduced operands: the sum of the products, at most 42 terms. -/
theorem dot_v {K : Usize} (a b : Array A9 K) (X Y : ℕ → F) (hK : K.val ≤ 42) (ha : AV a X)
    (hb : AV b Y) :
    ultrahonk_core.field.Fr.dot a b ⦃ c =>
      FV c (∑ k ∈ Finset.range K.val, X k * Y k) ⦄ := by
  unfold ultrahonk_core.field.Fr.dot
  apply spec_bind (dot_loop_v a b _ _)
  rintro ⟨la, lb⟩ hl
  simp only [lift]
  simp only [bind_ok]
  have hla : (Array.to_slice la).val.length = K.val := by simp [Array.val_to_slice]
  have hlb : (Array.to_slice lb).val.length = K.val := by simp [Array.val_to_slice]
  have hva : ∀ k < K.val, (Array.to_slice la).val[k]! = a.val[k]! := by
    intro k hk; rw [Array.val_to_slice]; exact (hl k hk).1
  have hvb : ∀ k < K.val, (Array.to_slice lb).val[k]! = b.val[k]! := by
    intro k hk; rw [Array.val_to_slice]; exact (hl k hk).2
  apply spec_bind (Claims.sop_spec (Array.to_slice la) (Array.to_slice lb) (by rw [hla, hlb]) (by rw [hla]; exact hK)
    (fun k hk => by
      rw [hla] at hk; rw [hva k hk, hvb k hk]; exact ⟨(ha k hk).1, (hb k hk).1⟩))
  rintro c ⟨hc, e⟩
  simp only [spec_ok]
  refine ⟨hc, ?_⟩
  rw [hla] at e
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  unfold Claims.S at e'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] at e'
  have hS : ∀ k ∈ Finset.range K.val, X k * Y k
      = ((value ((Array.to_slice la).val[k]!) : F) * (value ((Array.to_slice lb).val[k]!) : F))
        * (Rm⁻¹ * Rm⁻¹) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hva k hk', hvb k hk', ← (ha k hk').2, ← (hb k hk').2]
    unfold fv; ring
  rw [Finset.sum_congr rfl hS, ← Finset.sum_mul, ← e']
  unfold fv
  rw [show (2 : F) ^ 261 = Rm from rfl]
  field_simp [rm_ne]

/-- Entry `k` of a three-element literal array. -/
theorem AV_make3 (a0 a1 a2 : A9) (x0 x1 x2 : F) (h0 : FV a0 x0) (h1 : FV a1 x1)
    (h2 : FV a2 x2) :
    AV (Array.make 3#usize [a0, a1, a2]) (fun k => [x0, x1, x2].getD k 0) := by
  intro k hk; simp at hk; interval_cases k <;> simpa

theorem AV_make4 (a0 a1 a2 a3 : A9) (x0 x1 x2 x3 : F) (h0 : FV a0 x0) (h1 : FV a1 x1)
    (h2 : FV a2 x2) (h3 : FV a3 x3) :
    AV (Array.make 4#usize [a0, a1, a2, a3]) (fun k => [x0, x1, x2, x3].getD k 0) := by
  intro k hk; simp at hk; interval_cases k <;> simpa

@[step] theorem dot3 (a0 a1 a2 b0 b1 b2 : A9) (x0 x1 x2 y0 y1 y2 : F) (ha0 : FV a0 x0)
    (ha1 : FV a1 x1) (ha2 : FV a2 x2) (hb0 : FV b0 y0) (hb1 : FV b1 y1) (hb2 : FV b2 y2) :
    ultrahonk_core.field.Fr.dot (Array.make 3#usize [a0, a1, a2])
      (Array.make 3#usize [b0, b1, b2]) ⦃ c => FV c (x0 * y0 + x1 * y1 + x2 * y2) ⦄ := by
  apply spec_mono (dot_v _ _ _ _ (by decide) (AV_make3 _ _ _ _ _ _ ha0 ha1 ha2)
    (AV_make3 _ _ _ _ _ _ hb0 hb1 hb2))
  intro c hc; simpa [Finset.sum_range_succ, add_assoc] using hc

/-- `Fr::dot` of a literal array and an array argument, three terms. -/
@[step] theorem dot3' (a0 a1 a2 : A9) (b : Array A9 3#usize) (x0 x1 x2 : F) (Y : ℕ → F)
    (ha0 : FV a0 x0) (ha1 : FV a1 x1) (ha2 : FV a2 x2) (hb : AV b Y) :
    ultrahonk_core.field.Fr.dot (Array.make 3#usize [a0, a1, a2]) b
      ⦃ c => FV c (x0 * Y 0 + x1 * Y 1 + x2 * Y 2) ⦄ := by
  apply spec_mono (dot_v _ _ _ _ (by decide) (AV_make3 _ _ _ _ _ _ ha0 ha1 ha2) hb)
  intro c hc; simpa [Finset.sum_range_succ, add_assoc] using hc

@[step] theorem dot4 (a0 a1 a2 a3 b0 b1 b2 b3 : A9) (x0 x1 x2 x3 y0 y1 y2 y3 : F)
    (ha0 : FV a0 x0) (ha1 : FV a1 x1) (ha2 : FV a2 x2) (ha3 : FV a3 x3)
    (hb0 : FV b0 y0) (hb1 : FV b1 y1) (hb2 : FV b2 y2) (hb3 : FV b3 y3) :
    ultrahonk_core.field.Fr.dot (Array.make 4#usize [a0, a1, a2, a3])
      (Array.make 4#usize [b0, b1, b2, b3]) ⦃ c =>
        FV c (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) ⦄ := by
  apply spec_mono (dot_v _ _ _ _ (by decide) (AV_make4 _ _ _ _ _ _ _ _ ha0 ha1 ha2 ha3)
    (AV_make4 _ _ _ _ _ _ _ _ hb0 hb1 hb2 hb3))
  intro c hc; simpa [Finset.sum_range_succ, add_assoc] using hc

/-- `Fr::dot` of a literal array and an array argument, four terms. -/
@[step] theorem dot4' (a0 a1 a2 a3 : A9) (b : Array A9 4#usize) (x0 x1 x2 x3 : F)
    (Y : ℕ → F) (ha0 : FV a0 x0) (ha1 : FV a1 x1) (ha2 : FV a2 x2) (ha3 : FV a3 x3)
    (hb : AV b Y) :
    ultrahonk_core.field.Fr.dot (Array.make 4#usize [a0, a1, a2, a3]) b
      ⦃ c => FV c (x0 * Y 0 + x1 * Y 1 + x2 * Y 2 + x3 * Y 3) ⦄ := by
  apply spec_mono (dot_v _ _ _ _ (by decide) (AV_make4 _ _ _ _ _ _ _ _ ha0 ha1 ha2 ha3) hb)
  intro c hc; simpa [Finset.sum_range_succ, add_assoc] using hc

@[step] theorem dot6 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : A9)
    (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : F)
    (ha0 : FV a0 x0) (ha1 : FV a1 x1) (ha2 : FV a2 x2) (ha3 : FV a3 x3) (ha4 : FV a4 x4)
    (ha5 : FV a5 x5) (hb0 : FV b0 y0) (hb1 : FV b1 y1) (hb2 : FV b2 y2) (hb3 : FV b3 y3)
    (hb4 : FV b4 y4) (hb5 : FV b5 y5) :
    ultrahonk_core.field.Fr.dot (Array.make 6#usize [a0, a1, a2, a3, a4, a5])
      (Array.make 6#usize [b0, b1, b2, b3, b4, b5]) ⦃ c =>
        FV c (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 + x5 * y5) ⦄ := by
  have hA : AV (Array.make 6#usize [a0, a1, a2, a3, a4, a5])
      (fun k => [x0, x1, x2, x3, x4, x5].getD k 0) := by
    intro k hk; simp at hk; interval_cases k <;> simpa
  have hB : AV (Array.make 6#usize [b0, b1, b2, b3, b4, b5])
      (fun k => [y0, y1, y2, y3, y4, y5].getD k 0) := by
    intro k hk; simp at hk; interval_cases k <;> simpa
  apply spec_mono (dot_v _ _ _ _ (by decide) hA hB)
  intro c hc; simpa [Finset.sum_range_succ, add_assoc] using hc

@[step] theorem dot7 (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : A9)
    (x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 : F)
    (ha0 : FV a0 x0) (ha1 : FV a1 x1) (ha2 : FV a2 x2) (ha3 : FV a3 x3) (ha4 : FV a4 x4)
    (ha5 : FV a5 x5) (ha6 : FV a6 x6) (hb0 : FV b0 y0) (hb1 : FV b1 y1) (hb2 : FV b2 y2)
    (hb3 : FV b3 y3) (hb4 : FV b4 y4) (hb5 : FV b5 y5) (hb6 : FV b6 y6) :
    ultrahonk_core.field.Fr.dot (Array.make 7#usize [a0, a1, a2, a3, a4, a5, a6])
      (Array.make 7#usize [b0, b1, b2, b3, b4, b5, b6]) ⦃ c =>
        FV c (x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4 + x5 * y5 + x6 * y6) ⦄ := by
  have hA : AV (Array.make 7#usize [a0, a1, a2, a3, a4, a5, a6])
      (fun k => [x0, x1, x2, x3, x4, x5, x6].getD k 0) := by
    intro k hk; simp at hk; interval_cases k <;> simpa
  have hB : AV (Array.make 7#usize [b0, b1, b2, b3, b4, b5, b6])
      (fun k => [y0, y1, y2, y3, y4, y5, y6].getD k 0) := by
    intro k hk; simp at hk; interval_cases k <;> simpa
  apply spec_mono (dot_v _ _ _ _ (by decide) hA hB)
  intro c hc; simpa [Finset.sum_range_succ, add_assoc] using hc

/-! The `Element` defaults on `Fr`. -/

/-- `Fr::clone` returns its argument. -/
theorem fr_clone_ok (x : A9) : ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone x = ok x := by
  have hl : ∀ l : List U32, List.mapM_with_length core.clone.CloneU32.clone l = ok ⟨l, rfl⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.mapM_with_length, ih]
      simp [Functor.map]
  unfold ultrahonk_core.field.Fr.Insts.CoreCloneClone.clone core.array.CloneArray.clone
    Array.clone List.clone
  simp only [hl, bind_tc_ok]
  simp only [bind_ok]
  congr 1
  exact Std.Array.val_from x _

/-- Cloning an array of `Fr` keeps its values. -/
@[step] theorem clone_arr_v {n : Usize} (a : Array A9 n) (Y : ℕ → F) (ha : AV a Y) :
    core.array.CloneArray.clone ultrahonk_core.field.Fr.Insts.CoreCloneClone a
      ⦃ a' => AV a' Y ⦄ :=
  spec_mono (core.array.CloneArray.clone_spec _ a (fun x _ => fr_clone_ok x)) fun _ h => h ▸ ha

/-- `pv e = pv a * fv b + pv c * fv d` gives the same in `fv`. -/
theorem fv_of_pv2 {a b c d e : A9} (h : pv e = pv a * fv b + pv c * fv d) :
    fv e = fv a * fv b + fv c * fv d := by
  unfold fv pv at *; rw [h]; ring

/-- `mul_add` on `Fr` with factors of bounds `nb` and `nd`. -/
theorem ma_gen (FB FD : ultrahonk_core.field.Factor A9)
    (hlb : ∀ x, FB.sealedBoundInst.ReprInst.limbs x = ok x)
    (hld : ∀ x, FD.sealedBoundInst.ReprInst.limbs x = ok x) (nb nd : ℕ)
    (hS : 2 * (nb + nd) ≤ 168)
    (a b c d : A9) (x y z w : F) (ha : FV a x) (hc : FV c z) (hb : Fac nb b) (hd : Fac nd d)
    (ey : fv b = y) (ew : fv d = w) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement FB FD a b c d ⦃ e =>
        FV e (x * y + z * w) ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add.default
  simp only [hlb, hld, ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedWrap.wrap]
  have hB : value a * value b + value c * value d ≤ 168 * r^2 := by
    have m1 := Nat.mul_le_mul ha.1.2.le hb.2
    have m2 := Nat.mul_le_mul hc.1.2.le hd.2
    have m3 := Nat.mul_le_mul_right (r^2) hS
    have : 2 * r * (nb * r) + 2 * r * (nd * r) = 2 * (nb + nd) * r^2 := by ring
    omega
  step with mma_spec a b c d ha.1.1 hb.1 hc.1.1 hd.1 hB as ⟨e, he, ee⟩
  refine ⟨he, ?_⟩
  rw [fv_of_pv2 ee, ha.2, hc.2, ey, ew]

@[step] theorem ma_v (a b c d : A9) (x y z w : F) (ha : FV a x) (hb : FV b y) (hc : FV c z)
    (hd : FV d w) :
    ultrahonk_core.field.Element.mul_add.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        FV e (x * y + z * w) ⦄ :=
  ma_gen _ _ (fun _ => rfl) (fun _ => rfl) 2 2 (by norm_num) a b c d x y z w ha hc
    (fac_of_valid hb.1) (fac_of_valid hd.1) hb.2 hd.2

/-- `Fr::ZERO` holds `0`. -/
theorem zero_v : FV ultrahonk_core.field.Fr.ZERO 0 := by
  unfold ultrahonk_core.field.Fr.ZERO
  refine ⟨valid_ZERO.1, ?_⟩
  unfold fv; rw [valid_ZERO.2]; simp

@[step] theorem ms_v (a b c d : A9) (x y z w : F) (ha : FV a x) (hb : FV b y) (hc : FV c z)
    (hd : FV d w) :
    ultrahonk_core.field.Element.mul_sub.default
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        FV e (x * y - z * w) ⦄ := by
  unfold ultrahonk_core.field.Element.mul_sub.default
  step with sub_lazy_v _ _ 0 w zero_v hd as ⟨d1, hd1⟩
  apply spec_mono (ma_gen ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
    ultrahonk_core.field.Difference.Insts.Ultrahonk_coreFieldFactor
    (fun _ => rfl) (fun _ => rfl) 2 6 (by norm_num) a b c d1 x y z
    (0 - w) ha hc (fac_of_valid hb.1) hd1.1 hb.2 hd1.2)
  intro e he
  exact ⟨he.1, by rw [he.2]; ring⟩

/-- `mul_add_scaled` on `Fr`: `sg ka * a * b + sg kc * c * d`, after its bound checks. -/
theorem mas_fr (KA KC : I32) (FB FD : ultrahonk_core.field.Factor A9) (ka kc nb nd : U32)
    (hKA : core.num.I32.unsigned_abs KA = ok ka) (hKC : core.num.I32.unsigned_abs KC = ok kc)
    (hlb : ∀ x, FB.sealedBoundInst.ReprInst.limbs x = ok x)
    (hld : ∀ x, FD.sealedBoundInst.ReprInst.limbs x = ok x)
    (hnb : FB.sealedBoundInst.BOUND = ok nb) (hnd : FD.sealedBoundInst.BOUND = ok nd)
    (hka : ka.val ≤ 35) (hkc : kc.val ≤ 35) (hnb6 : nb.val ≤ 6) (hnd6 : nd.val ≤ 6)
    (hS : 2 * (ka.val * nb.val + kc.val * nd.val) ≤ 168)
    (a b c d : A9) (ha : Valid a) (hc : Valid c) (hb : Fac nb.val b) (hd : Fac nd.val d) :
    ultrahonk_core.field.Element.mul_add_scaled.default KA KC
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement FB FD a b c d ⦃ e =>
        Valid e ∧ pv e = sg (decide (KA < 0#i32)) ka * pv a * fv b
          + sg (decide (KC < 0#i32)) kc * pv c * fv d ⦄ := by
  unfold ultrahonk_core.field.Element.mul_add_scaled.default
  simp only [hKA, hKC, hlb, hld, hnb, hnd]
  have hk1 : ka ≤ ultrahonk_core.field.mont.SCALE_MAX := by
    unfold ultrahonk_core.field.mont.SCALE_MAX; scalar_tac
  have hk2 : kc ≤ ultrahonk_core.field.mont.SCALE_MAX := by
    unfold ultrahonk_core.field.mont.SCALE_MAX; scalar_tac
  step*
  simp only [ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedRepr.limbs,
    ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldSealedWrap.wrap]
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

/-- `mul_add_scaled::<1, -k>` on `Fr` with `Fr` factors: `a * b - k * c * d`. -/
theorem mas_1_neg (KC : I32) (k : U32) (hKC : core.num.I32.unsigned_abs KC = ok k)
    (hneg : KC < 0#i32) (hk : k.val ≤ 35)
    (a b c d : A9) (x y z w : F) (ha : FV a x) (hb : FV b y) (hc : FV c z) (hd : FV d w) :
    ultrahonk_core.field.Element.mul_add_scaled.default 1#i32 KC
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        FV e (x * y - (k.val : F) * (z * w)) ⦄ := by
  apply spec_mono (mas_fr 1#i32 KC _ _ 1#u32 k 2#u32 2#u32 (by uabs) hKC
    (fun _ => rfl) (fun _ => rfl) bound_fr bound_fr (by simp) hk (by simp) (by simp)
    (by simp; omega) a b c d ha.1 hc.1 (by simpa using fac_of_valid hb.1)
    (by simpa using fac_of_valid hd.1))
  rintro e ⟨he, h⟩
  refine ⟨he, ?_⟩
  have h' : fv e = fv a * fv b - (k.val : F) * (fv c * fv d) := by
    rw [show fv e = pv e * Rm⁻¹ from rfl, h]; simp [sg, hneg]; unfold pv fv; ring
  rw [h', ha.2, hb.2, hc.2, hd.2]

@[step] theorem mas_1_m9 (a b c d : A9) (x y z w : F) (ha : FV a x) (hb : FV b y)
    (hc : FV c z) (hd : FV d w) :
    ultrahonk_core.field.Element.mul_add_scaled.default 1#i32 (-9)#i32
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        FV e (x * y - 9 * (z * w)) ⦄ := by
  apply spec_mono (mas_1_neg (-9)#i32 9#u32 (by uabs) (by decide) (by simp) a b c d x y z w
    ha hb hc hd)
  intro e he; simpa using he

@[step] theorem mas_1_m2 (a b c d : A9) (x y z w : F) (ha : FV a x) (hb : FV b y)
    (hc : FV c z) (hd : FV d w) :
    ultrahonk_core.field.Element.mul_add_scaled.default 1#i32 (-2)#i32
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldElement
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor
      ultrahonk_core.field.Fr.Insts.Ultrahonk_coreFieldFactor a b c d ⦃ e =>
        FV e (x * y - 2 * (z * w)) ⦄ := by
  apply spec_mono (mas_1_neg (-2)#i32 2#u32 (by uabs) (by decide) (by simp) a b c d x y z w
    ha hb hc hd)
  intro e he; simpa using he

/-! The constants of `ultrahonk_core::relations`. -/

theorem u64_v (n : ℕ) (x : U64) (hx : x.val = n) :
    ultrahonk_core.field.Fr.from_u64_const x ⦃ c => FV c (n : F) ⦄ :=
  spec_mono (from_u64_const_spec x) fun c ⟨hc, e⟩ => ⟨hc, by rw [e, hx]⟩

@[step] theorem two_v : ultrahonk_core.relations.TWO ⦃ c => FV c 2 ⦄ := by
  unfold ultrahonk_core.relations.TWO
  exact spec_mono (u64_v 2 _ rfl) fun c h => by simpa using h

@[step] theorem three_v : ultrahonk_core.relations.THREE ⦃ c => FV c 3 ⦄ := by
  unfold ultrahonk_core.relations.THREE
  exact spec_mono (u64_v 3 _ rfl) fun c h => by simpa using h

@[step] theorem b_neg_v : ultrahonk_core.relations.B_NEG ⦃ c => FV c 17 ⦄ := by
  unfold ultrahonk_core.relations.B_NEG
  exact spec_mono (u64_v 17 _ rfl) fun c h => by simpa using h

@[step] theorem neg_half_v : ultrahonk_core.relations.NEG_HALF ⦃ c => FV c NH ⦄ := by
  unfold ultrahonk_core.relations.NEG_HALF
  exact spec_mono (fr_from_be_hex_spec _ (by unfold IsHex; decide)
    0x183227397098d014dc2822db40c0ac2e9419f4243cdcb848a1f0fac9f8000000
    (by decide) (by unfold r; norm_num)) fun c h => h

@[step] theorem limb_size_v : ultrahonk_core.relations.LIMB_SIZE ⦃ c => FV c LS ⦄ := by
  unfold ultrahonk_core.relations.LIMB_SIZE
  exact spec_mono (fr_from_be_hex_spec _ (by unfold IsHex; decide) (2 ^ 68)
    (by decide) (by unfold r; norm_num)) fun c h => h

@[step] theorem sublimb_v : ultrahonk_core.relations.SUBLIMB_SHIFTS ⦃ s =>
    AV s (fun k => SL ^ (k + 1)) ⦄ := by
  unfold ultrahonk_core.relations.SUBLIMB_SHIFTS
  step as ⟨i, hi⟩
  step with u64_v (2 ^ 14) i (by rw [hi]; norm_num [Nat.shiftLeft_eq, U64.size, U64.numBits]) as ⟨f0, h0⟩
  step as ⟨i1, hi1⟩
  step with u64_v (2 ^ 28) i1 (by rw [hi1]; norm_num [Nat.shiftLeft_eq, U64.size, U64.numBits]) as ⟨f1, h1⟩
  step as ⟨i2, hi2⟩
  step with u64_v (2 ^ 42) i2 (by rw [hi2]; norm_num [Nat.shiftLeft_eq, U64.size, U64.numBits]) as ⟨f2, h2⟩
  step as ⟨i3, hi3⟩
  step with u64_v (2 ^ 56) i3 (by rw [hi3]; norm_num [Nat.shiftLeft_eq, U64.size, U64.numBits]) as ⟨f3, h3⟩
  intro k hk; simp at hk
  interval_cases k
  · simpa [SL] using h0
  · simp only [SL]; norm_num; simpa using h1
  · simp only [SL]; norm_num; simpa using h2
  · simp only [SL]; norm_num; simpa using h3

@[step] theorem diag_v : ultrahonk_core.relations.POSEIDON2_INTERNAL_DIAGONAL ⦃ s =>
    AV s DG ⦄ := by
  unfold ultrahonk_core.relations.POSEIDON2_INTERNAL_DIAGONAL
  apply spec_bind (fr_from_be_hex_spec _ (by unfold IsHex; decide) (DGn 0) (by decide)
    (by unfold r DGn; norm_num)); intro f0 h0
  apply spec_bind (fr_from_be_hex_spec _ (by unfold IsHex; decide) (DGn 1) (by decide)
    (by unfold r DGn; norm_num)); intro f1 h1
  apply spec_bind (fr_from_be_hex_spec _ (by unfold IsHex; decide) (DGn 2) (by decide)
    (by unfold r DGn; norm_num)); intro f2 h2
  apply spec_bind (fr_from_be_hex_spec _ (by unfold IsHex; decide) (DGn 3) (by decide)
    (by unfold r DGn; norm_num)); intro f3 h3
  simp only [spec_ok]
  intro k hk; simp at hk; interval_cases k <;> simpa [DG] using ‹_›

end Rel.Core
