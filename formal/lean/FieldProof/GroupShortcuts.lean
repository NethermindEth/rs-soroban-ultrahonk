import FieldProof.ParserHost
/-! The two MSM shortcuts give develop's point in the group model of `src/group.rs`, for every
addition that `sums` can hold. The proof uses `a + 0 = a` and `0 + b = b`, and no other group
law. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace GroupModel

abbrev Pt := Array U8 64#usize
abbrev W4 := Array U64 4#usize
abbrev Sums := Slice group.Sum

/-- The point at infinity. -/
abbrev O : Pt := group.INFINITY

/-! ### The laws of the addition -/

theorem eq_of_spec {α : Type} {x : Result α} {y : α} (h : x ⦃ z => z = y ⦄) : x = ok y := by
  cases e : x <;> rw [e] at h <;> simp_all

theorem total {α : Type} {x : Result α} (h : x ⦃ _ => True ⦄) : ∃ y, x = ok y := by
  cases e : x <;> rw [e] at h <;> simp_all

theorem same_point_eq (a b : Pt) : host_log.same_point a b = ok (decide (a = b)) := by
  apply eq_of_spec
  apply spec_mono (Parser.same_point_spec a b)
  intro x h
  have e : a.val = b.val ↔ a = b := ⟨fun h => Std.Array.ext _ _ h, fun h => by rw [h]⟩
  exact Bool.eq_iff_iff.mpr (h.trans (e.trans decide_eq_true_iff.symm))

theorem listed_total (s : Sums) (a b : Pt) : group.listed s a b ⦃ _ => True ⦄ := by
  unfold group.listed group.listed_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => s.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ s.length)
  · intro i hi
    unfold group.listed_loop.body
    dsimp only
    split
    · step as ⟨x, hx⟩
      simp only [same_point_eq, bind_ok]
      split
      · split
        · simp
        · step as ⟨j, hj⟩; constructor <;> scalar_tac
      · step as ⟨j, hj⟩; constructor <;> scalar_tac
    · simp
  · simp

theorem add_total (s : Sums) (a b : Pt) : ∃ c, group.add s a b = ok c := by
  apply total
  unfold group.add
  simp only [same_point_eq, bind_ok]
  split
  · simp
  · split
    · simp
    · exact listed_total s a b

theorem zero_add (s : Sums) (b : Pt) : group.add s O b = ok b := by
  unfold group.add
  simp [same_point_eq]

theorem add_zero (s : Sums) (a : Pt) : group.add s a O = ok a := by
  unfold group.add
  simp only [same_point_eq, bind_ok]
  by_cases h : a = O <;> simp [h]

/-! ### Scalar multiples -/

/-- The bit of `w` that step `i` of `mul` tests. -/
def bit (w : W4) (i : ℕ) : Bool := (w.val[i / 64]!).val.testBit (i % 64)

/-- One step of `mul`, on any invariant `J` that doubling and adding keep. -/
theorem mul_inv (s : Sums) (p : Pt) (w : W4) (J : ℕ → Pt → Prop) (h0 : J 256 O)
    (hs : ∀ i acc, i < 256 → J (i + 1) acc → ∃ d, group.add s acc acc = ok d ∧
      if bit w i then ∃ e, group.add s d p = ok e ∧ J i e else J i d) :
    group.mul s p w ⦃ q => J 0 q ⦄ := by
  unfold group.mul group.mul_loop
  apply loop.spec_decr_nat (measure := fun (x : Pt × Usize) => x.2.val)
    (inv := fun (x : Pt × Usize) => x.2.val ≤ 256 ∧ J x.2.val x.1)
  · rintro ⟨acc, i⟩ ⟨hi, hJ⟩
    unfold group.mul_loop.body
    dsimp only at hi hJ ⊢
    split
    · step as ⟨i1, hi1⟩
      have hi2 : i.val = i1.val + 1 := by scalar_tac
      rw [hi2] at hJ
      obtain ⟨d, hd, hb⟩ := hs i1.val acc (by omega) hJ
      simp only [hd, bind_ok]
      step as ⟨q, hq⟩
      step as ⟨x, hx⟩
      step as ⟨m, hm⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      have hzb : z = 1#u64 ↔ bit w i1.val = true := by
        have e : z.val = (x.val >>> (i1.val % 64)) % 2 := by
          simp [hz, hy, hm, Nat.and_one_is_mod]
        have hx' : x = w.val[i1.val / 64]! := by
          rw [hx, getElem!_pos _ _ (by simp; omega)]; simp [hq]
        have hb : bit w i1.val = true ↔ z.val = 1 := by
          rw [bit, ← hx', Nat.testBit_eq_decide_div_mod_eq, e, Nat.shiftRight_eq_div_pow]
          exact decide_eq_true_iff
        rw [hb]
        constructor
        · intro h; rw [h]; rfl
        · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
      split
      · rename_i h
        rw [ite_eq_left (hzb.mp h)] at hb
        obtain ⟨e, he, hJ'⟩ := hb
        simp only [he, bind_ok, spec_ok]
        exact ⟨by omega, hJ', by omega⟩
      · rename_i h
        rw [ite_eq_right (fun e => h (hzb.mpr e))] at hb
        simp only [spec_ok]
        exact ⟨by omega, hb, by omega⟩
    · have : i.val = 0 := by scalar_tac
      rw [this] at hJ
      simpa using hJ
  · exact ⟨by simp, by simpa using h0⟩

theorem mul_total (s : Sums) (p : Pt) (w : W4) : ∃ q, group.mul s p w = ok q := by
  apply total
  apply spec_mono (mul_inv s p w (fun _ _ => True) trivial ?_) (fun _ _ => trivial)
  intro i acc _ _
  obtain ⟨d, hd⟩ := add_total s acc acc
  obtain ⟨e, he⟩ := add_total s d p
  refine ⟨d, hd, ?_⟩
  split
  · exact ⟨e, he, trivial⟩
  · trivial

/-- `w * 0 = 0`. -/
theorem mul_inf (s : Sums) (w : W4) : group.mul s O w = ok O := by
  apply eq_of_spec
  apply mul_inv s O w (fun _ a => a = O) rfl
  rintro i acc - rfl
  refine ⟨O, zero_add s O, ?_⟩
  split
  · exact ⟨O, zero_add s O, rfl⟩
  · rfl

/-- The words of the scalar one. -/
abbrev one : W4 := Array.make 4#usize [1#u64, 0#u64, 0#u64, 0#u64]

theorem bit_one (i : ℕ) (hi : i < 256) : bit one i = decide (i = 0) := by
  unfold bit
  have h : i / 64 < 4 := by omega
  rcases Nat.eq_zero_or_pos (i / 64) with h0 | h0
  · rw [h0]
    have : i % 64 = i := by omega
    rw [this]
    have e : ((one.val[0]!) : U64).val = 1 := by simp [one, Array.make]
    rw [e]
    exact Bool.eq_iff_iff.mpr (by simp [Nat.testBit_one_eq_true_iff_self_eq_zero])
  · have hne : i ≠ 0 := by omega
    generalize i / 64 = k at h h0
    interval_cases k <;> simp [one, Array.make, hne]

/-- `1 * p = p`. -/
theorem mul_one (s : Sums) (p : Pt) : group.mul s p one = ok p := by
  apply eq_of_spec
  apply spec_mono (mul_inv s p one (fun i a => a = if i = 0 then p else O) (by simp) ?_)
  · intro q hq; simpa using hq
  · intro i acc hi h
    have h : acc = O := by simpa using h
    subst h
    refine ⟨O, zero_add s O, ?_⟩
    rw [bit_one i hi]
    by_cases h0 : i = 0
    · simp only [h0, decide_true, ite_true]; exact ⟨p, zero_add s p, rfl⟩
    · simp [h0]

/-! ### The MSM -/

noncomputable def addF (s : Sums) (a b : Pt) : Pt := (add_total s a b).choose
noncomputable def mulF (s : Sums) (p : Pt) (w : W4) : Pt := (mul_total s p w).choose
theorem add_eq (s : Sums) (a b : Pt) : group.add s a b = ok (addF s a b) :=
  (add_total s a b).choose_spec
theorem mul_eq (s : Sums) (p : Pt) (w : W4) : group.mul s p w = ok (mulF s p w) :=
  (mul_total s p w).choose_spec

/-- The sum of the terms, the last one first. -/
noncomputable def sum (s : Sums) : List (Pt × W4) → Pt
  | [] => O
  | t :: ts => addF s (sum s ts) (mulF s t.1 t.2)

theorem msm_eq (s : Sums) (ps : Slice Pt) (ws : Slice W4) (L : List (Pt × W4))
    (hp : ps.val = L.map (·.1)) (hw : ws.val = L.map (·.2)) :
    group.msm s ps ws = ok (sum s L) := by
  apply eq_of_spec
  have lp : ps.val.length = L.length := by rw [hp]; simp
  have lw : ws.val.length = L.length := by rw [hw]; simp
  unfold group.msm group.msm_loop
  apply loop.spec_decr_nat (measure := fun (x : Pt × Usize) => x.2.val)
    (inv := fun (x : Pt × Usize) => x.2.val ≤ L.length ∧ x.1 = sum s (L.drop x.2.val))
  · rintro ⟨acc, i⟩ ⟨hi, ha⟩
    unfold group.msm_loop.body
    dsimp only at hi ha ⊢
    split
    · step as ⟨i1, hi1⟩
      have hi2 : i.val = i1.val + 1 := by scalar_tac
      have hlt : i1.val < L.length := by omega
      step as ⟨p, hpe⟩
      step as ⟨w, hwe⟩
      simp only [mul_eq, add_eq, bind_ok, spec_ok]
      refine ⟨by omega, ?_, by omega⟩
      have e1 : p = L[i1.val].1 := by rw [hpe]; simp [hp]
      have e2 : w = L[i1.val].2 := by rw [hwe]; simp [hw]
      rw [List.drop_eq_getElem_cons hlt, sum, ← hi2, ← ha, e1, e2]
    · have : i.val = 0 := by scalar_tac
      rw [this] at ha
      simpa using ha
  · refine ⟨by simp [lp], ?_⟩
    have : (Slice.len ps).val = L.length := by simp [lp]
    rw [this, List.drop_length]; rfl

/-! ### The filter -/

abbrev zeroW : W4 := Array.repeat 4#usize 0#u64

theorem same_words_eq (a b : W4) : host_log.same_words a b = ok (decide (a = b)) := by
  apply eq_of_spec
  have key : a = b ↔ ∀ k < 4, a.val[k]! = b.val[k]! := by
    constructor
    · rintro rfl; simp
    · intro h
      apply Std.Array.ext
      apply List.ext_getElem (by simp)
      intro k h1 h2
      have := h k (by simpa using h1)
      rwa [getElem!_pos a.val k h1, getElem!_pos b.val k h2] at this
  unfold host_log.same_words
  step as ⟨a0, ha0⟩
  step as ⟨b0, hb0⟩
  have g : ∀ (c : W4) (k : ℕ) (x : U64) (h : k < c.val.length), x = c.val[k] → c.val[k]! = x := by
    intro c k x h e; rw [getElem!_pos c.val k h, e]
  have a0' := g a 0 a0 (by simp) (by simpa using ha0)
  have b0' := g b 0 b0 (by simp) (by simpa using hb0)
  split
  · step as ⟨a1, ha1⟩
    step as ⟨b1, hb1⟩
    have a1' := g a 1 a1 (by simp) (by simpa using ha1)
    have b1' := g b 1 b1 (by simp) (by simpa using hb1)
    split
    · step as ⟨a2, ha2⟩
      step as ⟨b2, hb2⟩
      have a2' := g a 2 a2 (by simp) (by simpa using ha2)
      have b2' := g b 2 b2 (by simp) (by simpa using hb2)
      split
      · step as ⟨a3, ha3⟩
        step as ⟨b3, hb3⟩
        have a3' := g a 3 a3 (by simp) (by simpa using ha3)
        have b3' := g b 3 b3 (by simp) (by simpa using hb3)
        rw [decide_eq_decide, key]
        constructor
        · intro h k hk
          interval_cases k <;> simp_all
        · intro h; have := h 3 (by omega); rwa [a3', b3'] at this
      · rename_i h; simp only [spec_ok]; symm; rw [decide_eq_false_iff_not, key]
        intro e; exact h (by have := e 2 (by omega); rwa [a2', b2'] at this)
    · rename_i h; simp only [spec_ok]; symm; rw [decide_eq_false_iff_not, key]
      intro e; exact h (by have := e 1 (by omega); rwa [a1', b1'] at this)
  · rename_i h; simp only [spec_ok]; symm; rw [decide_eq_false_iff_not, key]
    intro e; exact h (by have := e 0 (by omega); rwa [a0', b0'] at this)

/-- The filter's test. -/
def keep (dropInf : Bool) (t : Pt × W4) : Bool :=
  !(decide (t.2 = zeroW) || (dropInf && decide (t.1 = O)))

theorem kept_spec (ps : Slice Pt) (ws : Slice W4) (T : List (Pt × W4))
    (hp : ps.val = T.map (·.1)) (hw : ws.val = T.map (·.2)) (start : Usize)
    (hs : start.val ≤ T.length) (d : Bool) :
    group_checks.kept ps ws start d ⦃ qs ts =>
      ∃ K, K = (T.drop start.val).filter (keep d) ∧ qs.val = K.map (·.1) ∧
        ts.val = K.map (·.2) ⦄ := by
  have lp : ps.val.length = T.length := by rw [hp]; simp
  have lw : ws.val.length = T.length := by rw [hw]; simp
  have lmax : T.length ≤ Usize.max := by rw [← lp]; exact ps.property
  unfold group_checks.kept group_checks.kept_loop
  apply loop.spec_decr_nat
    (measure := fun (x : alloc.vec.Vec Pt × alloc.vec.Vec W4 × Usize) => T.length - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ T.length ∧ x.1.val.length ≤ x.2.2.val ∧
      ∃ K, K ++ (T.drop x.2.2.val).filter (keep d) = (T.drop start.val).filter (keep d) ∧
        x.1.val = K.map (·.1) ∧ x.2.1.val = K.map (·.2))
  · rintro ⟨qs, ts, i⟩ ⟨hi, hl, K, hK, h1, h2⟩
    unfold group_checks.kept_loop.body
    dsimp only at hi hl hK h1 h2 ⊢
    split
    · have hlt : i.val < T.length := by scalar_tac
      have lt2 : ts.val.length = qs.val.length := by rw [h1, h2]; simp
      step as ⟨w, hwe⟩
      have e2 : w = T[i.val].2 := by rw [hwe]; simp [hw]
      rw [List.drop_eq_getElem_cons hlt, List.filter_cons] at hK
      simp only [same_words_eq, bind_ok]
      apply spec_bind (Pₘ := fun b => b = !(keep d T[i.val]))
      · unfold keep
        rw [← e2]
        split
        · rename_i h; simp only [spec_ok]; simp [of_decide_eq_true h]
        · rename_i h
          split
          · rename_i hd
            step as ⟨p, hpe⟩
            have e1 : p = T[i.val].1 := by rw [hpe]; simp [hp]
            rw [same_point_eq, ← e1]
            simp_all
          · simp_all
      · intro b hb
        subst hb
        cases hk : keep d T[i.val]
        · simp only [Bool.not_false, ite_true, bind_ok]
          rw [hk] at hK
          step as ⟨j, hj⟩
          refine ⟨by omega, by omega, ⟨K, ?_, h1, h2⟩, by omega⟩
          rw [hj]; simpa using hK
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          rw [hk] at hK
          step as ⟨p, hpe⟩
          have e1 : p = T[i.val].1 := by rw [hpe]; simp [hp]
          step with alloc.vec.Vec.push_spec qs p (by omega) as ⟨qs1, hq⟩
          step with alloc.vec.Vec.push_spec ts w (by omega) as ⟨ts1, ht⟩
          step as ⟨j, hj⟩
          refine ⟨by omega, by rw [hq]; simp; omega, ⟨K ++ [T[i.val]], ?_, ?_, ?_⟩, by omega⟩
          · rw [hj]; simpa using hK
          · rw [hq, h1, e1]; simp
          · rw [ht, h2, e2]; simp
    · have : i.val = T.length := by scalar_tac
      rw [this, List.drop_length] at hK
      simp only [spec_ok]
      exact ⟨K, by simpa using hK, h1, h2⟩
  · exact ⟨hs, by simp, [], by simp, by simp, by simp⟩

/-- Leaving out the points at infinity keeps the sum. -/
theorem sum_drop (s : Sums) (T : List (Pt × W4)) :
    sum s (T.filter (keep true)) = sum s (T.filter (keep false)) := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    obtain ⟨p, w⟩ := t
    by_cases hw : w = zeroW
    · simpa [List.filter_cons, keep, hw] using ih
    · by_cases hp : p = O
      · subst hp
        have e : sum s ((O, w) :: T.filter (keep false)) = sum s (T.filter (keep false)) := by
          have h1 : mulF s O w = O := by
            have := (mul_eq s O w).symm.trans (mul_inf s w); simpa using this
          have h2 : ∀ a, addF s a O = a := fun a => by
            have := (add_eq s a O).symm.trans (add_zero s a); simpa using this
          rw [sum, h1, h2]
        simp only [List.filter_cons, keep, hw] at e ih ⊢
        simp at e ih ⊢
        rw [e]; exact ih
      · simp only [List.filter_cons, keep, hw, hp] at ih ⊢
        simp at ih ⊢
        rw [sum, sum, ih]

theorem check_msm_shortcuts : ∀ points scalars sums,
    group_checks.check_msm_shortcuts points scalars sums = ok true := by
  intro ps ws s
  apply eq_of_spec
  unfold group_checks.check_msm_shortcuts
  step as ⟨b, hb⟩
  split
  · simp
  · rename_i hne
    split
    · simp
    · rename_i hlen
      have hlen : ps.val.length = ws.val.length := by
        simpa using hlen
      have hpos : 0 < ps.val.length := by
        rcases Nat.eq_zero_or_pos ps.val.length with h | h
        · exact absurd (by simp_all) hne
        · exact h
      step as ⟨w, hwe⟩
      simp only [same_words_eq, bind_ok]
      split
      · rename_i hone
        have hone : w = one := of_decide_eq_true hone
        obtain ⟨T, hT⟩ : ∃ T, T = ps.val.zip ws.val := ⟨_, rfl⟩
        have hp : ps.val = T.map (·.1) := by
          rw [hT]; exact (List.map_fst_zip (by omega)).symm
        have hw : ws.val = T.map (·.2) := by
          rw [hT]; exact (List.map_snd_zip (by omega)).symm
        obtain ⟨t, T', rfl⟩ : ∃ t T', T = t :: T' := by
          cases T with
          | nil => rw [hp] at hpos; simp at hpos
          | cons t T' => exact ⟨t, T', rfl⟩
        have ht : t.2 = one := by rw [← hone, hwe]; simp [hw]
        have hk : keep false t = true := by
          have : one ≠ zeroW := by
            intro e
            have := congrArg (fun a : W4 => (a.val[0]!).val) e
            simp [Array.make, Array.repeat] at this
          simp [keep, ht, this]
        step with kept_spec ps ws _ hp hw 0#usize (by simp) false as ⟨q1, w1, f1, g1⟩
        rw [msm_eq s (alloc.vec.Vec.deref q1) (alloc.vec.Vec.deref w1) _
          (by simpa [alloc.vec.Vec.deref] using f1) (by simpa [alloc.vec.Vec.deref] using g1)]
        simp only [bind_ok]
        step with kept_spec ps ws _ hp hw 1#usize (by simp) true as ⟨q2, w2, f2, g2⟩
        rw [msm_eq s (alloc.vec.Vec.deref q2) (alloc.vec.Vec.deref w2) _
          (by simpa [alloc.vec.Vec.deref] using f2) (by simpa [alloc.vec.Vec.deref] using g2)]
        simp only [bind_ok]
        step as ⟨q, hq⟩
        have hq : q = t.1 := by rw [hq]; simp [hp]
        have h1 : mulF s t.1 t.2 = t.1 := by
          have := (mul_eq s t.1 one).symm.trans (mul_one s t.1)
          rw [ht]; simpa using this
        simp only [add_eq, bind_ok, same_point_eq, spec_ok]
        rw [List.filter_cons, ite_eq_left hk, sum, h1, sum_drop, hq]
        simp
      · simp

end GroupModel

/-- Both MSM shortcuts give develop's point, for every addition in which infinity is neutral. -/
theorem check_msm_shortcuts_holds : ∀ points scalars sums,
    group_checks.check_msm_shortcuts points scalars sums = ok true :=
  GroupModel.check_msm_shortcuts
