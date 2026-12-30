import FieldProof.ParserDefs
/-! Specs of the point check of `HostLog` in `src/host_log.rs`: it accepts exactly the
points `x || y` outside `bad`, and panics on a coordinate of `pB` or more. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)

/-- The point with bytes `p` is not in `bad`. -/
def OnCurve (bad : Slice (Array U8 64#usize)) (p : List U8) : Prop :=
  ∀ k < bad.length, (bad.val[k]!).val ≠ p

/-- The BN254 base-field modulus. -/
def pB : ℕ := 21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- Both parsers accept the point with bytes `p`: its coordinates are below `pB` and it is not in
`bad`. -/
def Good (bad : Slice (Array U8 64#usize)) (p : List U8) : Prop :=
  numAt p 0 < pB ∧ numAt p 1 < pB ∧ OnCurve bad p

/-- The coordinates of `x || y` are the numbers of `x` and `y`. -/
theorem good_append (bad : Slice (Array U8 64#usize)) (x y : Array U8 32#usize) :
    Good bad (x.val ++ y.val) ↔ Consistency.Core.beNum x < pB ∧
      Consistency.Core.beNum y < pB ∧ OnCurve bad (x.val ++ y.val) := by
  have hx : x.val.length = 32 := by simp
  have hy : y.val.length = 32 := by simp
  rw [Good, beNum_of_seg (x.val ++ y.val) 0 x (by simp [seg, hx]) (by simp),
    beNum_of_seg (x.val ++ y.val) 1 y (by simp [seg, hx, hy]) (by simp)]

/-- `same_point a b` tests byte equality. -/
theorem same_point_spec (a b : Array U8 64#usize) :
    host_log.same_point a b ⦃ e => (e = true ↔ a.val = b.val) ⦄ := by
  unfold host_log.same_point host_log.same_point_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 64 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 64 ∧ ∀ k < i.val, a.val[k]! = b.val[k]!)
  · rintro i ⟨hi, heq⟩
    unfold host_log.same_point_loop.body
    split
    · have hi64 : i.val < 64 := by scalar_tac
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hx' : x = a.val[i.val]! := by rw [hx, getElem!_pos]
      have hy' : y = b.val[i.val]! := by rw [hy, getElem!_pos]
      split
      · rename_i hne
        simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro hab
        have : x = y := by rw [hx', hy', hab]
        simp [this] at hne
      · rename_i hxy
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        by_cases hki : k < i.val
        · exact heq k hki
        · have : k = i.val := by omega
          subst this
          have : x = y := by apply UScalar.eq_of_val_eq; simpa using hxy
          rw [← hx', ← hy', this]
    · have : i.val = 64 := by scalar_tac
      simp only [spec_ok, true_iff]
      apply List.ext_getElem (by simp)
      intro k h1 h2
      have hk : k < 64 := by simpa using h1
      rw [← getElem!_pos, ← getElem!_pos, heq k (by omega)]
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `fp_in_range v` holds exactly when the number of `v` is below `pB`. -/
theorem fp_in_range_spec (v : Array U8 32#usize) :
    reference_proof.fp_in_range v ⦃ b => (b = true ↔ Consistency.Core.beNum v < pB) ⦄ := by
  unfold reference_proof.fp_in_range
  have hP : reference_shplemini.P ⦃ m => u256 m = pB ⦄ := by
    unfold reference_shplemini.P
    apply spec_mono (Library.from_words_spec _)
    intro m hm
    rw [Library.words_of_u256, hm 0 (by omega), hm 1 (by omega), hm 2 (by omega),
      hm 3 (by omega)]
    simp [Library.W, Array.make, pB]
  step with hP as ⟨m, hm⟩
  step with Tx.be_number_spec v as ⟨u, hu⟩
  apply spec_mono (Library.less_spec u m)
  intro b hb
  rw [hb, hu, hm]

/-- The reference `word_at` copies word `o` of `s`. -/
theorem word_at_spec (s : Slice U8) (start : Usize) (o : ℕ) (hs : start.val = 32 * o)
    (hl : 32 * (o + 1) ≤ s.length) :
    reference_verify.word_at s start ⦃ w => w.val = seg s.val o 1 ⦄ := by
  unfold reference_verify.word_at reference_verify.word_at_loop
  have hpl : s.length = s.val.length := rfl
  apply loop.spec_decr_nat (measure := fun (st : Array U8 32#usize × Usize) => 32 - st.2.val)
    (inv := fun (st : Array U8 32#usize × Usize) =>
      st.2.val ≤ 32 ∧ ∀ k < st.2.val, st.1.val[k]! = s.val[32 * o + k]!)
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    unfold reference_verify.word_at_loop.body
    simp only [reference_transcript.FIELD_ELEMENT_SIZE]
    dsimp only at hi ho ⊢
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      intro k hk
      rw [ha]
      by_cases hki : k = i.val
      · subst hki
        have e : i1.val = 32 * o + i.val := by omega
        rw [get_set_eq _ _ _ (by simpa using hi32), hx, getElem!_pos _ _ (by scalar_tac)]
        simp only [e]
      · rw [get_set_ne _ _ _ _ hki]
        exact ho k (by omega)
    · have : i.val = 32 := by scalar_tac
      simp only [spec_ok]
      apply List.ext_getElem (by rw [Tx.seg_length _ _ _ (by omega)]; simp)
      intro k hk1 hk2
      have hk : k < 32 := by simpa using hk1
      rw [← getElem!_pos, ← getElem!_pos, ho k (by omega),
        Tx.seg_get _ _ _ _ (by omega) (by omega)]
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `coordinates_in_range p` holds when both coordinates of `p` are below `pB`. -/
theorem coordinates_in_range_spec (p : Array U8 64#usize) (hx : numAt p.val 0 < pB)
    (hy : numAt p.val 1 < pB) : host_log.coordinates_in_range p ⦃ b => b = true ⦄ := by
  unfold host_log.coordinates_in_range
  have hs : p.to_slice.val = p.val := by simp
  have hl : p.to_slice.length = 64 := by simp
  step as ⟨s, hsv⟩
  subst hsv
  step with word_at_spec p.to_slice 0#usize 0 (by simp) (by omega) as ⟨a, ha⟩
  step with fp_in_range_spec a as ⟨b, hb⟩
  rw [hs] at ha
  rw [beNum_of_seg p.val 0 a ha (by simp)] at hb
  rw [ite_eq_left (hb.mpr hx)]
  step as ⟨s1, hsv1⟩
  subst hsv1
  step with word_at_spec p.to_slice 32#usize 1 (by simp) (by omega) as ⟨a1, ha1⟩
  rw [hs] at ha1
  apply spec_mono (fp_in_range_spec a1)
  intro b1 hb1
  rw [beNum_of_seg p.val 1 a1 ha1 (by simp)] at hb1
  exact hb1.mpr hy

/-- `good bad p`, for coordinates below `pB`, holds exactly when `p` is not in `bad`. For others it
panics. -/
theorem good_spec (bad : Slice (Array U8 64#usize)) (p : Array U8 64#usize)
    (hx : numAt p.val 0 < pB) (hy : numAt p.val 1 < pB) :
    host_log.good bad p ⦃ b => (b = true ↔ OnCurve bad p.val) ⦄ := by
  unfold host_log.good host_log.good_loop
  step with coordinates_in_range_spec p hx hy as ⟨b, hb⟩
  subst hb
  simp only [massert, ite_true]
  apply spec_bind (Pₘ := fun _ => True) (by simp)
  intro _ _
  apply loop.spec_decr_nat (measure := fun (i : Usize) => bad.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ bad.length ∧ ∀ k < i.val, (bad.val[k]!).val ≠ p.val)
  · rintro i ⟨hi, hne⟩
    unfold host_log.good_loop.body
    dsimp only
    split
    · step as ⟨a, ha⟩
      have ha' : a = bad.val[i.val]! := by rw [ha, getElem!_pos]
      step with same_point_spec a p as ⟨e, he⟩
      split
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro hg
        apply hg i.val (by scalar_tac)
        rw [← ha']; exact he.mp (by assumption)
      · step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro k hk
        by_cases hki : k < i.val
        · exact hne k hki
        · have : k = i.val := by omega
          subst this
          rw [← ha']
          intro h
          simp_all
    · have : i.val = bad.length := by scalar_tac
      simp only [spec_ok, true_iff]
      intro k hk
      exact hne k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `join x y` is `x || y`. -/
theorem join_spec (x y : Array U8 32#usize) :
    host_log.join x y ⦃ p => p.val = x.val ++ y.val ⦄ := by
  unfold host_log.join host_log.join_loop
  apply loop.spec_decr_nat (measure := fun (st : Array U8 64#usize × Usize) => 32 - st.2.val)
    (inv := fun (st : Array U8 64#usize × Usize) => st.2.val ≤ 32 ∧ ∀ k < st.2.val,
      st.1.val[k]! = x.val[k]! ∧ st.1.val[32 + k]! = y.val[k]!)
  · rintro ⟨out, i⟩ ⟨hi, ho⟩
    unfold host_log.join_loop.body
    dsimp only at hi ho ⊢
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step as ⟨a, hav⟩
      step as ⟨out1, hout1⟩
      step as ⟨b, hbv⟩
      step as ⟨i3, hi3⟩
      step as ⟨out2, hout2⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, ?_, by omega⟩
      intro k hk
      rw [hout2, hout1]
      by_cases hki : k = i.val
      · subst hki
        rw [get_set_ne _ _ _ i.val (by omega), get_set_eq _ _ _ (by simp; omega),
          show 32 + i.val = i3.val by omega, get_set_eq _ _ _ (by simp; omega), hav, hbv,
          getElem!_pos x.val i.val (by scalar_tac), getElem!_pos y.val i.val (by scalar_tac)]
        exact ⟨rfl, rfl⟩
      · have := ho k (by omega)
        rw [get_set_ne _ _ _ k (by omega), get_set_ne _ _ _ k hki,
          get_set_ne _ _ _ (32 + k) (by omega), get_set_ne _ _ _ (32 + k) (by omega)]
        exact this
    · have : i.val = 32 := by scalar_tac
      simp only [spec_ok]
      apply List.ext_getElem (by simp)
      intro k h1 h2
      have hk : k < 64 := by simpa using h1
      rw [← getElem!_pos]
      by_cases hk32 : k < 32
      · rw [(ho k (by omega)).1, List.getElem_append_left (by simp; omega), ← getElem!_pos]
      · obtain ⟨j, rfl⟩ : ∃ j, k = 32 + j := ⟨k - 32, by omega⟩
        rw [(ho j (by omega)).2, getElem!_pos y.val j (by simp; omega)]
        simp [List.getElem_append_right]
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- The coordinates of `p = x || y` are below `pB` when `x` and `y` are. -/
theorem join_lt (x y : Array U8 32#usize) (p : Array U8 64#usize) (hp : p.val = x.val ++ y.val)
    (hx : Consistency.Core.beNum x < pB) (hy : Consistency.Core.beNum y < pB) :
    numAt p.val 0 < pB ∧ numAt p.val 1 < pB := by
  have hxl : x.val.length = 32 := by simp
  have hyl : y.val.length = 32 := by simp
  rw [← beNum_of_seg p.val 0 x (by simp [hp, seg, hxl]) (by simp),
    ← beNum_of_seg p.val 1 y (by simp [hp, seg, hxl, hyl]) (by simp)]
  exact ⟨hx, hy⟩

/-- `HostLog`'s `Curve::point`, for coordinates below `pB`: `x || y` when it is not in `bad`. -/
theorem host_point_spec (h : host_log.HostLog) (x y : Array U8 32#usize)
    (hx : Consistency.Core.beNum x < pB) (hy : Consistency.Core.beNum y < pB) :
    host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.point h x y ⦃ o =>
      match o with
      | some p => p.val = x.val ++ y.val ∧ OnCurve h.bad (x.val ++ y.val)
      | none => ¬ OnCurve h.bad (x.val ++ y.val) ⦄ := by
  unfold host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.point
  step with join_spec x y as ⟨p, hp⟩
  have hlt := join_lt x y p hp hx hy
  step with good_spec h.bad p hlt.1 hlt.2 as ⟨b, hb⟩
  rw [hp] at hb
  split
  · simp only [spec_ok]; exact ⟨hp, hb.mp (by assumption)⟩
  · simp only [spec_ok]; simp_all

/-- `HostLog`'s `CurveCheck::is_on_curve`, for coordinates below `pB`: `p` is not in `bad`. -/
theorem host_on_curve_spec (h : host_log.HostLog) (p : Array U8 64#usize)
    (hx : numAt p.val 0 < pB) (hy : numAt p.val 1 < pB) :
    host_log.HostLog.Insts.Field_proofReference_proofCurveCheck.is_on_curve h p ⦃ b =>
      (b = true ↔ OnCurve h.bad p.val) ⦄ := by
  unfold host_log.HostLog.Insts.Field_proofReference_proofCurveCheck.is_on_curve
  exact good_spec h.bad p hx hy

end Parser
