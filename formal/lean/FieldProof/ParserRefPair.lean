import FieldProof.ParserRef
import FieldProof.ParserCoreLoad
/-! Specs of the pairing-point object of the reference parser `src/reference_proof.rs`, against
the model of `ParserPair`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq RV)
open Claims (U4)

/-- The reference `read_limbs` reads words `0 .. 8`. -/
theorem read_limbs_spec (rd : reference_transcript.Reader) (pf : Slice U8) (hp : rd.pos.val = 0)
    (hl : 32 * 8 ≤ pf.length) :
    reference_proof.read_limbs rd pf ⦃ L rd' =>
      rd'.pos.val = 32 * 8 ∧ ∀ k < 8, (lim L k).val = seg pf.val k 1 ⦄ := by
  unfold reference_proof.read_limbs reference_proof.read_limbs_loop
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader × L8 × Usize) => 8 - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ 8 ∧ st.1.pos.val = 32 * st.2.2.val ∧
      ∀ k < st.2.2.val, (lim st.2.1 k).val = seg pf.val k 1)
  · rintro ⟨rd1, L, i⟩ ⟨hi, hp1, hv⟩
    unfold reference_proof.read_limbs_loop.body
    simp only [reference_transcript.PAIRING_POINTS_SIZE]
    dsimp only at hi hp1 hv ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step with ref_word_spec rd1 pf i.val hp1 (by omega) as ⟨w, rd2, hw, hp2⟩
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

/-- `any_nonzero limb e` is `false` exactly when the first `e` bytes are zero. -/
theorem any_nonzero_spec (limb : Array U8 32#usize) (e : Usize) (he : e.val ≤ 32) :
    reference_proof.any_nonzero limb e ⦃ b =>
      (b = false ↔ ∀ j < e.val, limb.val[j]! = 0#u8) ⦄ := by
  unfold reference_proof.any_nonzero reference_proof.any_nonzero_loop
  apply loop.spec_decr_nat (measure := fun (j : Usize) => 32 - j.val)
    (inv := fun (j : Usize) => j.val ≤ e.val ∧ ∀ k < j.val, limb.val[k]! = 0#u8)
  · rintro j ⟨hj, hz⟩
    unfold reference_proof.any_nonzero_loop.body
    split
    · step as ⟨x, hx⟩
      have hx' : x = limb.val[j.val]! := by rw [hx, getElem!_pos]
      split
      · simp only [spec_ok, Bool.true_eq_false, false_iff]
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

/-- The reference `point`: the point of limbs `f .. f + 4` when the host accepts it. -/
theorem ref_point_spec (h : host_log.HostLog) (L : L8) (f : Usize) (hf : f.val + 3 < 8) :
    reference_proof.point HR h L f ⦃ res =>
      match res with
      | .Ok p => p.val = comb (lim L f.val).val (lim L (f.val + 1)).val ++
            comb (lim L (f.val + 2)).val (lim L (f.val + 3)).val ∧
          Good h.bad (comb (lim L f.val).val (lim L (f.val + 1)).val ++
            comb (lim L (f.val + 2)).val (lim L (f.val + 3)).val)
      | .Err e => e = .InvalidPoint ∧ ¬ Good h.bad (comb (lim L f.val).val
            (lim L (f.val + 1)).val ++ comb (lim L (f.val + 2)).val (lim L (f.val + 3)).val) ⦄ := by
  unfold reference_proof.point
  rw [ref_combine_eq]
  step as ⟨a0, ha0⟩
  step as ⟨i1, hi1⟩
  step as ⟨a1, ha1⟩
  step with combine_spec a0 a1 as ⟨x, hx⟩
  step as ⟨i2, hi2⟩
  step as ⟨a2, ha2⟩
  step as ⟨i3, hi3⟩
  step as ⟨a3, ha3⟩
  step with combine_spec a2 a3 as ⟨y, hy⟩
  step with try_from_xy_spec h x y as ⟨res, hb⟩
  have e0 : a0 = lim L f.val := by simp only [lim]; rw [ha0, getElem!_pos]
  have e1 : a1 = lim L (f.val + 1) := by simp only [lim]; rw [← hi1, ha1, getElem!_pos]
  have e2 : a2 = lim L (f.val + 2) := by simp only [lim]; rw [← hi2, ha2, getElem!_pos]
  have e3 : a3 = lim L (f.val + 3) := by simp only [lim]; rw [← hi3, ha3, getElem!_pos]
  rw [hx, hy, e0, e1, e2, e3] at hb
  split <;> simp_all

theorem ref_width_spec (i i1 : Usize) (h : i1.val = i.val % 2) :
    (if i1 = 0#usize then ok reference_transcript.LOW_LIMB_BYTES
      else ok reference_transcript.HIGH_LIMB_BYTES) ⦃ w => w.val = wd i.val ⦄ := by
  unfold reference_transcript.LOW_LIMB_BYTES reference_transcript.HIGH_LIMB_BYTES wd
  split
  · rename_i hc
    have : i.val % 2 = 0 := by rw [← h, hc]; rfl
    simp [this]
  · rename_i hc
    have : i.val % 2 ≠ 0 := by
      intro h0; apply hc; apply UScalar.eq_of_val_eq; simp [h, h0]
    simp [this]

/-- The reference `pairing_points`: the two points when every limb fits and the host accepts
both; otherwise the error of the first failing check. -/
theorem ref_pairing_points_spec (h : host_log.HostLog) (L : L8) :
    reference_proof.pairing_points HR h L ⦃ res =>
      match res with
      | .Ok ps => Fit L ∧ Good h.bad (P0 L) ∧ Good h.bad (P1 L) ∧
          (ps.val[0]!).val = P0 L ∧ (ps.val[1]!).val = P1 L
      | .Err e => (¬ Fit L ∧ e = .LimbOutOfRange) ∨ (Fit L ∧ ¬ Good h.bad (P0 L) ∧ e = .InvalidPoint) ∨
          (Fit L ∧ Good h.bad (P0 L) ∧ ¬ Good h.bad (P1 L) ∧ e = .InvalidPoint) ⦄ := by
  unfold reference_proof.pairing_points reference_proof.pairing_points_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 8 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 8 ∧
      ∀ i' < i.val, ∀ j < 32 - wd i', (lim L i').val[j]! = 0#u8)
  · rintro i ⟨hi, hf⟩
    unfold reference_proof.pairing_points_loop.body
    simp only [reference_transcript.PAIRING_POINTS_SIZE, reference_transcript.FIELD_ELEMENT_SIZE]
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨i1, hi1⟩
      step with ref_width_spec i i1 (by scalar_tac) as ⟨w, hw⟩
      step as ⟨a, ha⟩
      have ha' : a = lim L i.val := by simp only [lim]; rw [ha, getElem!_pos]
      have hw32 : w.val ≤ 32 := by rw [hw]; unfold wd; split <;> omega
      step as ⟨m, hm⟩
      step with any_nonzero_spec a m (by omega) as ⟨b, hb⟩
      split
      · simp only [spec_ok]
        left
        refine ⟨fun hF => ?_, trivial⟩
        have := hb.mpr (fun j hj => by rw [ha']; exact hF i.val hi8 j (by rw [← hw]; omega))
        simp_all
      · step as ⟨i2, hi2⟩
        refine ⟨by scalar_tac, fun i' hi' j hj => ?_, by scalar_tac⟩
        by_cases hii : i' < i.val
        · exact hf i' hii j hj
        · rename_i hnb
          obtain rfl : i' = i.val := by scalar_tac
          rw [← ha']
          exact (hb.mp (by simpa using hnb)) j (by rw [hm, hw]; exact hj)
    · have hF : Fit L := fun i' hi' => hf i' (by scalar_tac)
      step with ref_point_spec h L 0#usize (by simp) as ⟨r, hr⟩
      have e0 : comb (lim L 0).val (lim L (0 + 1)).val ++ comb (lim L (0 + 2)).val
          (lim L (0 + 3)).val = P0 L := rfl
      rw [e0] at hr
      rcases r with p0 | e
      · obtain ⟨hp0, hg0⟩ := hr
        bok
        step with ref_point_spec h L 4#usize (by simp) as ⟨r1, hr1⟩
        have e1 : comb (lim L 4).val (lim L (4 + 1)).val ++ comb (lim L (4 + 2)).val
            (lim L (4 + 3)).val = P1 L := rfl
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

/-- The reference `is_infinity`: the point's bytes are zero. -/
theorem ref_is_infinity_spec (p : Array U8 64#usize) :
    reference_proof.is_infinity p ⦃ b => (b = true ↔ p.val = Z64) ⦄ := by
  unfold reference_proof.is_infinity reference_proof.is_infinity_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 64 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 64 ∧ ∀ k < i.val, p.val[k]! = 0#u8)
  · rintro i ⟨hi, hz⟩
    unfold reference_proof.is_infinity_loop.body
    simp only [reference_transcript.GROUP_ELEMENT_SIZE]
    split
    · step as ⟨x, hx⟩
      have hx' : x = p.val[i.val]! := by rw [hx, getElem!_pos]
      split
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro hp
        have : x = 0#u8 := by
          rw [hx', hp, Z64, getElem!_pos _ _ (by simp; scalar_tac), List.getElem_replicate]
        simp_all
      · step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        by_cases hki : k < i.val
        · exact hz k hki
        · rename_i hx0
          rw [show k = i.val by omega, ← hx']
          apply UScalar.eq_of_val_eq; simpa using hx0
    · have : i.val = 64 := by scalar_tac
      simp only [spec_ok, true_iff, Z64]
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb
      rw [← getElem!_pos]; exact hz k (by simp at hk; omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

open Classical in
/-- The reference `count_infinity` counts the points with zero bytes. -/
theorem ref_count_infinity_spec (ps : Array (Array U8 64#usize) 2#usize) :
    reference_proof.count_infinity ps ⦃ c =>
      c.val = (if (ps.val[0]!).val = Z64 then 1 else 0) + (if (ps.val[1]!).val = Z64 then 1 else 0) ⦄ := by
  unfold reference_proof.count_infinity reference_proof.count_infinity_loop
  apply loop.spec_decr_nat (measure := fun (st : Usize × Usize) => 2 - st.2.val)
    (inv := fun (st : Usize × Usize) => st.2.val ≤ 2 ∧
      st.1.val = (if 0 < st.2.val ∧ (ps.val[0]!).val = Z64 then 1 else 0) +
        (if 1 < st.2.val ∧ (ps.val[1]!).val = Z64 then 1 else 0))
  · rintro ⟨c, k⟩ ⟨hk, hc⟩
    unfold reference_proof.count_infinity_loop.body
    dsimp only at hk hc ⊢
    split
    · step as ⟨a, ha⟩
      have ha' : a = ps.val[k.val]! := by rw [ha, getElem!_pos]
      step with ref_is_infinity_spec a as ⟨b, hb⟩
      rw [ha'] at hb
      have hc2 : c.val ≤ 2 := by rw [hc]; split <;> split <;> omega
      split
      · step as ⟨c1, hc1⟩
        step as ⟨k1, hk1⟩
        have hz := hb.mp (by assumption)
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hc1, hk1, hc]
        have : k.val = 0 ∨ k.val = 1 := by scalar_tac
        rcases this with h0 | h0 <;> rw [h0] at hz ⊢ <;> simp only [hz] <;> simp
      · step as ⟨k1, hk1⟩
        have hz : ¬ (ps.val[k.val]!).val = Z64 := fun e => by simp_all
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hk1, hc]
        have : k.val = 0 ∨ k.val = 1 := by scalar_tac
        rcases this with h0 | h0 <;> rw [h0] at hz ⊢ <;> simp only [hz] <;> simp
    · have : k.val = 2 := by scalar_tac
      simp only [spec_ok]
      rw [hc, this]
      simp
  · simp

/-- The reference `decode_limbs` holds each limb's number modulo `r`. -/
theorem decode_limbs_spec (L : L8) :
    reference_proof.decode_limbs L ⦃ a =>
      ∀ k < 8, u256 (a.val[k]!) = Consistency.Core.beNum (lim L k) % r ⦄ := by
  unfold reference_proof.decode_limbs reference_proof.decode_limbs_loop
  step with Claims.zero_spec as ⟨u, hu⟩
  apply loop.spec_decr_nat
    (measure := fun (st : Array U4 8#usize × Usize) => 8 - st.2.val)
    (inv := fun st => st.2.val ≤ 8 ∧
      ∀ k < st.2.val, u256 (st.1.val[k]!) = Consistency.Core.beNum (lim L k) % r)
  · rintro ⟨v, i⟩ ⟨hi, hv⟩
    unfold reference_proof.decode_limbs_loop.body
    simp only [reference_transcript.PAIRING_POINTS_SIZE]
    dsimp only at hi hv ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨a, ha⟩
      have ha' : a = lim L i.val := by simp only [lim]; rw [ha, getElem!_pos]
      step with Tx.decode_spec a as ⟨f, hf⟩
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

/-- A number reduced modulo `r` is the canonical value of its cast. -/
theorem rv_mod (x : U4) (n : ℕ) (h : u256 x = n % r) : RV x (n : Sumcheck.F) :=
  ⟨by rw [h]; exact Nat.mod_lt _ (by unfold r; norm_num), by rw [h]; simp⟩

/-- The reference pairing-point object at words `0 .. 8`: the error of `ppErr`, or the number
of each limb. -/
theorem read_pairing_object_spec (h : host_log.HostLog) (rd : reference_transcript.Reader)
    (pf : Slice U8) (hp : rd.pos.val = 0) (hl : 32 * 8 ≤ pf.length) :
    reference_proof.read_pairing_object HR rd pf h ⦃ res rd' =>
      rd'.pos.val = 32 * 8 ∧ ∃ L : L8, (∀ k < 8, (lim L k).val = seg pf.val k 1) ∧
      match res with
      | .Ok a => ppErr h.bad L = none ∧
          ∀ k < 8, RV (a.val[k]!) (Consistency.Core.beNum (lim L k) : Sumcheck.F)
      | .Err e => ∃ q, e = ofPE q ∧ ppErr h.bad L = some q ⦄ := by
  unfold reference_proof.read_pairing_object
  step with read_limbs_spec rd pf hp hl as ⟨L, rd1, hp1, hL⟩
  step with ref_pairing_points_spec h L as ⟨r, hr⟩
  rcases r with ps | e
  · obtain ⟨hF, hg0, hg1, e0, e1⟩ := hr
    bok
    step with ref_count_infinity_spec ps as ⟨c, hc⟩
    rw [e0, e1] at hc
    have hc' : c.val = infc L := by rw [hc, infc]
    split
    · rename_i h1
      simp only [spec_ok, uncurry']
      refine ⟨hp1, L, hL, ?_⟩
      have : infc L = 1 := by rw [← hc', h1]; rfl
      exact ⟨.PointAtInfinity, rfl, by simp [ppErr, hF, hg0, hg1, this]⟩
    · rename_i h1
      step with decode_limbs_spec L as ⟨a, ha⟩
      refine ⟨hp1, L, hL, ?_, fun k hk => rv_mod _ _ (ha k hk)⟩
      have : infc L ≠ 1 := fun h2 => h1 (by apply UScalar.eq_of_val_eq; rw [hc', h2]; rfl)
      simp [ppErr, hF, hg0, hg1, this]
  · berr
    refine ⟨hp1, L, hL, ?_⟩
    rcases hr with ⟨hF, rfl⟩ | ⟨hF, hg, rfl⟩ | ⟨hF, hg0, hg1, rfl⟩
    · exact ⟨.LimbOutOfRange, rfl, by simp [ppErr, hF]⟩
    · exact ⟨.InvalidPoint, rfl, by simp [ppErr, hF, hg]⟩
    · exact ⟨.InvalidPoint, rfl, by simp [ppErr, hF, hg0, hg1]⟩

end Parser
