import FieldProof.ParserCore
/-! The model of the pairing-point object, and the specs of its checks in
`ultrahonk_core::proof`: the limb widths, the two points and their infinity count. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)
open Rel.Core (FV)

/-- `lo + hi * 2^136` from the last 17 bytes of `lo` and the last 15 of `hi`. -/
def comb (lo hi : List U8) : List U8 := hi.drop 17 ++ lo.drop 15

theorem combine_spec (lo hi : Array U8 32#usize) :
    ultrahonk_core.proof.combine_limbs lo hi ⦃ a => a.val = comb lo.val hi.val ⦄ := by
  unfold ultrahonk_core.proof.combine_limbs ultrahonk_core.proof.HIGH_LIMB_BYTES
    ultrahonk_core.proof.LOW_LIMB_BYTES ultrahonk_core.types.FIELD_ELEMENT_SIZE
  step*
  rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post, i1_post, i_post]
  have hlo : lo.val.length = 32 := by simp
  have hhi : hi.val.length = 32 := by simp
  simp [List.setSlice!, comb, hlo, hhi, Array.repeat]
  rw [List.take_of_length_le (by simp [hhi]), List.take_of_length_le (by simp [hlo])]

/-- The reference's `combine_limbs` is the core's. -/
theorem ref_combine_eq : reference_proof.combine_limbs = ultrahonk_core.proof.combine_limbs := by
  funext lo hi
  unfold reference_proof.combine_limbs ultrahonk_core.proof.combine_limbs
    ultrahonk_core.proof.HIGH_LIMB_BYTES ultrahonk_core.proof.LOW_LIMB_BYTES
    ultrahonk_core.types.FIELD_ELEMENT_SIZE reference_transcript.HIGH_LIMB_BYTES
    reference_transcript.LOW_LIMB_BYTES reference_transcript.FIELD_ELEMENT_SIZE
  rfl

abbrev L8 := Array (Array U8 32#usize) 8#usize

/-- Limb `i` of `L`. -/
abbrev lim (L : L8) (i : ℕ) : Array U8 32#usize := L.val[i]!

/-- Bytes limb `i` may use: 17 for a low limb, 15 for a high one. -/
def wd (i : ℕ) : ℕ := if i % 2 = 0 then 17 else 15

/-- Every limb fits its width. -/
def Fit (L : L8) : Prop := ∀ i < 8, ∀ j < 32 - wd i, (lim L i).val[j]! = 0#u8

/-- The bytes of the first pairing point. -/
noncomputable def P0 (L : L8) : List U8 := comb (lim L 0).val (lim L 1).val ++ comb (lim L 2).val (lim L 3).val

/-- The bytes of the second pairing point. -/
noncomputable def P1 (L : L8) : List U8 := comb (lim L 4).val (lim L 5).val ++ comb (lim L 6).val (lim L 7).val

/-- The bytes of the point at infinity. -/
def Z64 : List U8 := List.replicate 64 0#u8

open Classical in
/-- How many of the two pairing points are at infinity. -/
noncomputable def infc (L : L8) : ℕ := (if P0 L = Z64 then 1 else 0) + (if P1 L = Z64 then 1 else 0)

open Classical in
/-- The error of the pairing-point object, if any. -/
noncomputable def ppErr (bad : Slice (Array U8 64#usize)) (L : L8) : Option PE :=
  if Fit L then
    if Good bad (P0 L) then
      if Good bad (P1 L) then
        if infc L = 1 then some .PointAtInfinity else none
      else some .InvalidPoint
    else some .InvalidPoint
  else some .LimbOutOfRange

/-- Equal limbs give equal limb arrays. -/
theorem arr_ext {α : Type} {n : Usize} (A B : Array α n) (h : A.val = B.val) : A = B :=
  Aeneas.Std.Array.ext A B h

theorem L8_ext (A B : L8) (h : ∀ k < 8, (lim A k).val = (lim B k).val) : A = B := by
  apply arr_ext
  apply List.ext_getElem (by simp)
  intro k h1 h2
  have hk : k < 8 := by simpa using h1
  rw [← getElem!_pos, ← getElem!_pos]
  exact arr_ext _ _ (h k hk)

/-- `limbs` reads words `0 .. 8`. -/
theorem limbs_spec (rd : ultrahonk_core.proof.Reader) (pf : Slice U8) (hp : rd.pos.val = 0)
    (hl : 32 * 8 ≤ pf.length) :
    ultrahonk_core.proof.Reader.limbs rd pf ⦃ L rd' =>
      rd'.pos.val = 32 * 8 ∧ ∀ k < 8, (lim L k).val = seg pf.val k 1 ⦄ := by
  unfold ultrahonk_core.proof.Reader.limbs ultrahonk_core.proof.Reader.limbs_loop
  apply loop.spec_decr_nat
    (measure := fun (st : ultrahonk_core.proof.Reader × L8 × Usize) => 8 - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ 8 ∧ st.1.pos.val = 32 * st.2.2.val ∧
      ∀ k < st.2.2.val, (lim st.2.1 k).val = seg pf.val k 1)
  · rintro ⟨rd1, L, i⟩ ⟨hi, hp1, hv⟩
    unfold ultrahonk_core.proof.Reader.limbs_loop.body
    simp only [ultrahonk_core.types.PAIRING_POINTS_SIZE]
    dsimp only at hi hp1 hv ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step with word_spec rd1 pf i.val hp1 (by omega) as ⟨w, rd2, hw, hp2⟩
      step as ⟨L1, hL1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [lim, hL1]
      by_cases hki : k = i.val
      · subst hki; rw [get_set_eq _ _ _ (by simpa using hi8)]; exact hw
      · rw [get_set_ne _ _ _ _ hki]; exact hv k (by omega)
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok, uncurry']
      exact ⟨by rw [hp1, this], fun k hk => hv k (by omega)⟩
  · exact ⟨by simp, by simpa using hp, fun k hk => by simp at hk⟩

/-- `limb_fits limb width`: the bytes before the last `width` are zero. -/
theorem limb_fits_spec (limb : Array U8 32#usize) (width : Usize) (hw : width.val ≤ 32) :
    ultrahonk_core.proof.limb_fits limb width ⦃ b =>
      (b = true ↔ ∀ j < 32 - width.val, limb.val[j]! = 0#u8) ⦄ := by
  unfold ultrahonk_core.proof.limb_fits ultrahonk_core.proof.limb_fits_loop
  apply loop.spec_decr_nat (measure := fun (j : Usize) => 32 - j.val)
    (inv := fun (j : Usize) => j.val ≤ 32 - width.val ∧ ∀ k < j.val, limb.val[k]! = 0#u8)
  · rintro j ⟨hj, hz⟩
    unfold ultrahonk_core.proof.limb_fits_loop.body
    simp only [ultrahonk_core.types.FIELD_ELEMENT_SIZE]
    step as ⟨m, hm⟩
    split
    · step as ⟨x, hx⟩
      have hx' : x = limb.val[j.val]! := by rw [hx, getElem!_pos]
      split
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro h
        have := h j.val (by scalar_tac)
        rw [← hx'] at this
        simp_all
      · step as ⟨j1, hj1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        by_cases hkj : k < j.val
        · exact hz k hkj
        · rename_i hx0
          rw [show k = j.val by omega, ← hx']
          apply UScalar.eq_of_val_eq; simpa using hx0
    · simp only [spec_ok, true_iff]
      intro k hk
      exact hz k (by scalar_tac)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `pairing_point` with `HostLog`: the point of the four limbs when it is not in
`bad`. -/
theorem pairing_point_spec (h : host_log.HostLog) (a b c d : Array U8 32#usize) :
    ultrahonk_core.proof.pairing_point HC h a b c d ⦃ res =>
      match res with
      | .Ok p => p.val = comb a.val b.val ++ comb c.val d.val ∧
          Good h.bad (comb a.val b.val ++ comb c.val d.val)
      | .Err e => e = .InvalidPoint ∧ ¬ Good h.bad (comb a.val b.val ++ comb c.val d.val) ⦄ := by
  unfold ultrahonk_core.proof.pairing_point
  step with combine_spec a b as ⟨x, hx⟩
  step with combine_spec c d as ⟨y, hy⟩
  step with checked_point_spec h x y as ⟨o, ho⟩
  rw [hx, hy] at ho
  split <;> simp_all

theorem width_spec (i i1 : Usize) (h : i1.val = i.val % 2) :
    (if i1 = 0#usize then ok ultrahonk_core.proof.LOW_LIMB_BYTES
      else ok ultrahonk_core.proof.HIGH_LIMB_BYTES) ⦃ w => w.val = wd i.val ⦄ := by
  unfold ultrahonk_core.proof.LOW_LIMB_BYTES ultrahonk_core.proof.HIGH_LIMB_BYTES wd
  split
  · rename_i hc
    have : i.val % 2 = 0 := by rw [← h, hc]; rfl
    simp [this]
  · rename_i hc
    have : i.val % 2 ≠ 0 := by
      intro h0; apply hc; apply UScalar.eq_of_val_eq; simp [h, h0]
    simp [this]

/-- `pairing_points` with `HostLog`: the two points when every limb fits and the host
accepts both; otherwise the error of the first failing check. -/
theorem pairing_points_spec (h : host_log.HostLog) (L : L8) :
    ultrahonk_core.proof.pairing_points HC h L ⦃ res =>
      match res with
      | .Ok ps => Fit L ∧ Good h.bad (P0 L) ∧ Good h.bad (P1 L) ∧
          (ps.val[0]!).val = P0 L ∧ (ps.val[1]!).val = P1 L
      | .Err e => (¬ Fit L ∧ e = .LimbOutOfRange) ∨ (Fit L ∧ ¬ Good h.bad (P0 L) ∧ e = .InvalidPoint) ∨
          (Fit L ∧ Good h.bad (P0 L) ∧ ¬ Good h.bad (P1 L) ∧ e = .InvalidPoint) ⦄ := by
  unfold ultrahonk_core.proof.pairing_points ultrahonk_core.proof.pairing_points_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 8 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 8 ∧
      ∀ i' < i.val, ∀ j < 32 - wd i', (lim L i').val[j]! = 0#u8)
  · rintro i ⟨hi, hf⟩
    unfold ultrahonk_core.proof.pairing_points_loop.body
    simp only [ultrahonk_core.types.PAIRING_POINTS_SIZE]
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨i1, hi1⟩
      step with width_spec i i1 (by scalar_tac) as ⟨w, hw⟩
      step as ⟨a, ha⟩
      have ha' : a = lim L i.val := by simp only [lim]; rw [ha, getElem!_pos]
      have hw32 : w.val ≤ 32 := by rw [hw]; unfold wd; split <;> omega
      step with limb_fits_spec a w hw32 as ⟨b, hb⟩
      split
      · step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, fun i' hi' j hj => ?_, by scalar_tac⟩
        by_cases hii : i' < i.val
        · exact hf i' hii j hj
        · obtain rfl : i' = i.val := by scalar_tac
          rw [← ha']
          exact (hb.mp (by assumption)) j (by rw [hw]; exact hj)
      · simp only [spec_ok]
        left
        refine ⟨fun hF => ?_, trivial⟩
        have := hb.mpr (fun j hj => by rw [ha']; exact hF i.val hi8 j (by rw [← hw]; exact hj))
        simp_all
    · have hF : Fit L := fun i' hi' => hf i' (by scalar_tac)
      step as ⟨a0, ha0⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step with pairing_point_spec h a0 a1 a2 a3 as ⟨r, hr⟩
      have e0 : comb a0.val a1.val ++ comb a2.val a3.val = P0 L := by
        simp [P0, lim, ha0, ha1, ha2, ha3]
      rw [e0] at hr
      rcases r with p0 | e
      · obtain ⟨hp0, hg0⟩ := hr
        bok
        step as ⟨a4, ha4⟩
        step as ⟨a5, ha5⟩
        step as ⟨a6, ha6⟩
        step as ⟨a7, ha7⟩
        step with pairing_point_spec h a4 a5 a6 a7 as ⟨r1, hr1⟩
        have e1 : comb a4.val a5.val ++ comb a6.val a7.val = P1 L := by
          simp [P1, lim, ha4, ha5, ha6, ha7]
        rw [e1] at hr1
        rcases r1 with p1 | e
        · obtain ⟨hp1, hg1⟩ := hr1
          bok
          simp only [spec_ok]
          exact ⟨hF, hg0, hg1, by simpa [Array.make] using hp0, by simpa [Array.make] using hp1⟩
        · berr
          exact Or.inr (Or.inr ⟨hF, hg0, hr1.2, hr1.1⟩)
      · berr
        exact Or.inr (Or.inl ⟨hF, hr.2, hr.1⟩)
  · exact ⟨by simp, fun i' hi' => by simp at hi'⟩

/-- `HostLog`'s `Curve::is_infinity`: the point's bytes are zero. -/
theorem host_inf_spec (h : host_log.HostLog) (p : host_log.Bytes64) :
    HC.is_infinity h p ⦃ b => (b = true ↔ p.val = Z64) ⦄ := by
  show host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.is_infinity h p ⦃ _ ⦄
  unfold host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.is_infinity
  apply spec_mono (same_point_spec p _)
  intro b hb
  rw [hb]; simp [Z64, Array.repeat]

theorem from_bool_spec (b : Bool) :
    lift (core.convert.num.FromUsizeBool.from b) ⦃ i => i.val = if b then 1 else 0 ⦄ := by
  cases b <;> simp [lift, core.convert.num.FromUsizeBool.from]

open Classical in
/-- `infinities` counts the points with zero bytes. -/
theorem infinities_spec (h : host_log.HostLog) (ps : Array host_log.Bytes64 2#usize) :
    ultrahonk_core.proof.infinities HC h ps ⦃ c =>
      c.val = (if (ps.val[0]!).val = Z64 then 1 else 0) + (if (ps.val[1]!).val = Z64 then 1 else 0) ⦄ := by
  unfold ultrahonk_core.proof.infinities
  step as ⟨t, ht⟩
  step with host_inf_spec h t as ⟨b, hb⟩
  step with from_bool_spec b as ⟨i0, hi0⟩
  step as ⟨t1, ht1⟩
  step with host_inf_spec h t1 as ⟨b1, hb1⟩
  step with from_bool_spec b1 as ⟨i1, hi1⟩
  have e0 : t = ps.val[0]! := by rw [ht, getElem!_pos]
  have e1 : t1 = ps.val[1]! := by rw [ht1, getElem!_pos]
  subst e0 e1
  have u0 : i0.val ≤ 1 := by rw [hi0]; split <;> simp
  have u1 : i1.val ≤ 1 := by rw [hi1]; split <;> simp
  step as ⟨c, hc⟩
  rw [hc, hi0, hi1]
  cases b <;> cases b1 <;> simp_all

/-- `limb_values` holds the number of each limb. -/
theorem limb_values_spec (L : L8) :
    ultrahonk_core.proof.limb_values L ⦃ a =>
      ∀ k < 8, FV (a.val[k]!) (Consistency.Core.beNum (lim L k) : Sumcheck.F) ⦄ := by
  unfold ultrahonk_core.proof.limb_values ultrahonk_core.proof.limb_values_loop
  simp only [ultrahonk_core.field.Fr.zero_array, bind_ok]
  apply loop.spec_decr_nat
    (measure := fun (st : Array ultrahonk_core.field.Fr 8#usize × Usize) => 8 - st.2.val)
    (inv := fun st => st.2.val ≤ 8 ∧
      ∀ k < st.2.val, FV (st.1.val[k]!) (Consistency.Core.beNum (lim L k) : Sumcheck.F))
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold ultrahonk_core.proof.limb_values_loop.body
    simp only [ultrahonk_core.types.PAIRING_POINTS_SIZE]
    dsimp only at hi hv ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨a, ha⟩
      have ha' : a = lim L i.val := by simp only [lim]; rw [ha, getElem!_pos]
      step with PublicInputs.from_array_v a as ⟨f, hf⟩
      step as ⟨v1, hv1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      rw [hv1]
      by_cases hki : k = i.val
      · subst hki; rw [get_set_eq _ _ _ (by simpa using hi8), ← ha']; exact hf
      · rw [get_set_ne _ _ _ _ hki]; exact hv k (by omega)
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok]
      exact fun k hk => hv k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- The pairing-point object at words `0 .. 8`: the error of `ppErr`, or the number of each
limb. -/
theorem pairing_object_spec (h : host_log.HostLog) (rd : ultrahonk_core.proof.Reader)
    (pf : Slice U8) (hp : rd.pos.val = 0) (hl : 32 * 8 ≤ pf.length) :
    ultrahonk_core.proof.Reader.pairing_object HC rd h pf ⦃ res rd' =>
      rd'.pos.val = 32 * 8 ∧ ∃ L : L8, (∀ k < 8, (lim L k).val = seg pf.val k 1) ∧
      match res with
      | .Ok a => ppErr h.bad L = none ∧
          ∀ k < 8, FV (a.val[k]!) (Consistency.Core.beNum (lim L k) : Sumcheck.F)
      | .Err e => ppErr h.bad L = some e ⦄ := by
  unfold ultrahonk_core.proof.Reader.pairing_object
  step with limbs_spec rd pf hp hl as ⟨L, rd1, hp1, hL⟩
  step with pairing_points_spec h L as ⟨r, hr⟩
  rcases r with ps | e
  · obtain ⟨hF, hg0, hg1, e0, e1⟩ := hr
    bok
    step with infinities_spec h ps as ⟨c, hc⟩
    rw [e0, e1] at hc
    have hc' : c.val = infc L := by rw [hc, infc]
    split
    · rename_i h1
      simp only [spec_ok, uncurry']
      refine ⟨hp1, L, hL, ?_⟩
      have : infc L = 1 := by rw [← hc', h1]; rfl
      simp [ppErr, hF, hg0, hg1, this]
    · rename_i h1
      step with limb_values_spec L as ⟨a, ha⟩
      refine ⟨hp1, L, hL, ?_, ha⟩
      have : infc L ≠ 1 := fun h2 => h1 (by apply UScalar.eq_of_val_eq; rw [hc', h2]; rfl)
      simp [ppErr, hF, hg0, hg1, this]
  · berr
    refine ⟨hp1, L, hL, ?_⟩
    rcases hr with ⟨hF, rfl⟩ | ⟨hF, hg, rfl⟩ | ⟨hF, hg0, hg1, rfl⟩ <;> simp_all [ppErr]

end Parser
