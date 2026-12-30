import FieldProof.FoldModel
/-! Develop's fold in `src/reference_pairing.rs` on the recording host: it follows `FoldPost`
from any log with room for six calls. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

open Parser (L8 lim Fit Good P0 P1 Z64 PE)
open Sumcheck (F)
open Claims (U4)

abbrev HLR := host_log.HostLog.Insts.Field_proofReference_proofCurveCheck

/-- The reference's result as the model's: `none` for an error the fold never returns. -/
def refOut : core.result.Result Unit reference_error.VerifyError → Option (Except PE Bool)
  | .Ok _ => some (.ok true)
  | .Err .ShpleminiFailed => some (.ok false)
  | .Err .LimbOutOfRange => some (.error .LimbOutOfRange)
  | .Err .InvalidPoint => some (.error .InvalidPoint)
  | .Err .PointAtInfinity => some (.error .PointAtInfinity)
  | .Err _ => none

/-- The reference's error of a pairing-point error. -/
def refErr : PE → reference_error.VerifyError
  | .LimbOutOfRange => .LimbOutOfRange
  | .InvalidPoint => .InvalidPoint
  | .PointAtInfinity => .PointAtInfinity
  | .ProofLength => .ProofLength
  | .NonCanonicalField => .NonCanonicalField

/-- The reference `pairing_points_are_default` tests every value for zero. -/
theorem ref_default_spec (v : Array U4 8#usize) (hv : ∀ k < 8, u256 (v.val[k]!) < r) :
    reference_pairing.pairing_points_are_default v ⦃ b =>
      (b = true ↔ ∀ k < 8, (u256 (v.val[k]!) : F) = 0) ⦄ := by
  unfold reference_pairing.pairing_points_are_default
    reference_pairing.pairing_points_are_default_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 8 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 8 ∧ ∀ k < i.val, (u256 (v.val[k]!) : F) = 0)
  · rintro i ⟨hi, hz⟩
    unfold reference_pairing.pairing_points_are_default_loop.body
    simp only [reference_transcript.PAIRING_POINTS_SIZE]
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨u, hu⟩
      have hu' : u = v.val[i.val]! := by rw [hu, getElem!_pos]
      step with Sumcheck.is_zero_spec u (hu' ▸ hv i.val hi8) as ⟨b, hb⟩
      split
      · step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        by_cases hki : k < i.val
        · exact hz k hki
        · rw [show k = i.val by omega, ← hu']; exact hb.mp (by assumption)
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro h
        have := hb.mpr (by rw [hu']; exact h i.val hi8)
        simp_all
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok, true_iff]
      intro k hk; exact hz k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `limb_bytes` holds the 32 big-endian bytes of every value. -/
theorem limb_bytes_spec (v : Array U4 8#usize) :
    reference_pairing.limb_bytes v ⦃ W => W = LW (fun k => u256 (v.val[k]!)) ⦄ := by
  unfold reference_pairing.limb_bytes reference_pairing.limb_bytes_loop
  apply spec_mono (P₀ := fun W => ∀ k < 8, (lim W k).val = Tx.be32 (u256 (v.val[k]!)))
  · apply loop.spec_decr_nat
      (measure := fun (s : Array (Array U8 32#usize) 8#usize × Usize) => 8 - s.2.val)
      (inv := fun (s : Array (Array U8 32#usize) 8#usize × Usize) => s.2.val ≤ 8 ∧
        ∀ k < s.2.val, (lim s.1 k).val = Tx.be32 (u256 (v.val[k]!)))
    · rintro ⟨W, i⟩ ⟨hi, hw⟩
      unfold reference_pairing.limb_bytes_loop.body
      simp only [reference_transcript.PAIRING_POINTS_SIZE]
      dsimp only at hi hw ⊢
      split
      · have hi8 : i.val < 8 := by scalar_tac
        step as ⟨u, hu⟩
        have hu' : u = v.val[i.val]! := by rw [hu, getElem!_pos]
        step with Tx.encode_spec u as ⟨a, ha⟩
        step as ⟨W1, hW1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        simp only [lim] at hw ⊢
        rw [hW1]
        by_cases hki : k = i.val
        · rw [hki, Tx.get_set_eq _ _ _ (by simp; omega), ha, hu']
        · rw [Tx.get_set_ne _ _ _ _ hki]; exact hw k (by omega)
      · have : i.val = 8 := by scalar_tac
        simp only [spec_ok]
        intro k hk; exact hw k (by omega)
    · exact ⟨by simp, fun k hk => by simp at hk⟩
  · intro W hW
    exact lw_eq W _ hW

/-- `pairing_points_to_g1`: the two points, or the error of `foldErr`. -/
theorem to_g1_spec (hl : HL) (v : Array U4 8#usize) :
    reference_pairing.pairing_points_to_g1 hl v ⦃ res =>
      match res with
      | .Ok (a, b) => Fit (LW fun k => u256 (v.val[k]!)) ∧
          Good hl.bad (P0 (LW fun k => u256 (v.val[k]!))) ∧
          Good hl.bad (P1 (LW fun k => u256 (v.val[k]!))) ∧
          a.val = P0 (LW fun k => u256 (v.val[k]!)) ∧ b.val = P1 (LW fun k => u256 (v.val[k]!))
      | .Err e => ∃ pe, e = refErr pe ∧ foldErr hl.bad (LW fun k => u256 (v.val[k]!)) = some pe ⦄ := by
  unfold reference_pairing.pairing_points_to_g1
  step with limb_bytes_spec v as ⟨W, hW⟩
  subst hW
  generalize LW (fun k => u256 (v.val[k]!)) = L
  have hpp : reference_proof.pairing_points HLR hl L =
      reference_proof.pairing_points Parser.HR hl L := rfl
  rw [hpp]
  apply spec_bind (Parser.ref_pairing_points_spec hl L)
  rintro (ps | e) hps
  · obtain ⟨hF, g0, g1, e0, e1⟩ := hps
    bok
    step as ⟨a0, ha0⟩
    step as ⟨a1, ha1⟩
    exact ⟨hF, g0, g1, by rw [ha0, ← getElem!_pos]; exact e0,
      by rw [ha1, ← getElem!_pos]; exact e1⟩
  · berr
    rcases hps with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩
    · exact ⟨_, rfl, foldErr_read (Or.inl ⟨h1, rfl⟩)⟩
    · exact ⟨_, rfl, foldErr_read (Or.inr (Or.inl ⟨h1, h2, rfl⟩))⟩
    · exact ⟨_, rfl, foldErr_read (Or.inr (Or.inr ⟨h1, h2, h3, rfl⟩))⟩

/-- The reference separator hashes the four points in order and reduces the digest. -/
theorem ref_separator_spec (hl : HL) (q0 q1 p0 p1 : Array U8 64#usize) (hr : Room hl 1) :
    reference_pairing.recursion_separator hl q0 q1 p0 p1 ⦃ u hl' =>
      u256 u = Consistency.Core.beNum (dAt hl.answers.digests hl.digests_used.val) % r ∧
      ∃ D : alloc.vec.Vec U8, D.val = q0.val ++ q1.val ++ p0.val ++ p1.val ∧
        Step hl hl' [.Keccak D] 1 0 0 ⦄ := by
  unfold reference_pairing.recursion_separator
  step as ⟨t0, ht0⟩
  step with Tx.extend_spec (alloc.vec.Vec.new U8) t0 (by simp [ht0] ; scalar_tac) as ⟨e0, he0⟩
  step as ⟨t1, ht1⟩
  step with Tx.extend_spec e0 t1 (by simp [he0, ht0, ht1] ; scalar_tac) as ⟨e1, he1⟩
  step as ⟨t2, ht2⟩
  step with Tx.extend_spec e1 t2 (by simp [he1, he0, ht0, ht1, ht2] ; scalar_tac) as ⟨e2, he2⟩
  step as ⟨t3, ht3⟩
  step with Tx.extend_spec e2 t3 (by simp [he2, he1, he0, ht0, ht1, ht2, ht3] ; scalar_tac)
    as ⟨e3, he3⟩
  step with keccak_vec_spec hl e3 hr as ⟨d, hl1, hd, hs⟩
  step with Tx.decode_spec d as ⟨u, hu⟩
  exact ⟨by rw [hu, hd], e3, by simp [he3, he2, he1, he0, ht0, ht1, ht2, ht3], hs⟩

/-- The reference `fold_pairing_points` from a log with room for five calls: the pair itself for
the default object, the error of `foldErr`, or the two sums of `Folded`. -/
theorem ref_fold_points_spec (hl : HL) (v : Array U4 8#usize)
    (hv : ∀ k < 8, u256 (v.val[k]!) < r) (p0 p1 : Array U8 64#usize) (hr : Room hl 5) :
    reference_pairing.fold_pairing_points hl v p0 p1 ⦃ res hl' =>
      ((∀ k < 8, (u256 (v.val[k]!) : F) = 0) → res = .Ok (p0, p1) ∧ hl' = hl) ∧
      (¬ (∀ k < 8, (u256 (v.val[k]!) : F) = 0) →
        match foldErr hl.bad (LW fun k => u256 (v.val[k]!)) with
        | some e => res = .Err (refErr e) ∧ hl' = hl
        | none => ∃ f, res = .Ok f ∧ Folded hl (LW fun k => u256 (v.val[k]!)) p0 p1 f hl') ⦄ := by
  unfold reference_pairing.fold_pairing_points
  step with ref_default_spec v hv as ⟨b, hb⟩
  split
  · rename_i h
    simp only [WP.spec_ok, uncurry']
    exact ⟨fun _ => by simp, fun hn => absurd (hb.mp h) hn⟩
  · rename_i h
    have hd : ¬ ∀ k < 8, (u256 (v.val[k]!) : F) = 0 := fun h' => h (hb.mpr h')
    refine spec_mono (P₀ := fun (x : core.result.Result (Array U8 64#usize × Array U8 64#usize)
        reference_error.VerifyError × HL) =>
      match foldErr hl.bad (LW fun k => u256 (v.val[k]!)) with
        | some e => x.1 = .Err (refErr e) ∧ x.2 = hl
        | none => ∃ f, x.1 = .Ok f ∧ Folded hl (LW fun k => u256 (v.val[k]!)) p0 p1 f x.2) ?_
      fun x hx => ⟨fun h' => absurd h' hd, fun _ => hx⟩
    apply spec_bind (to_g1_spec hl v)
    generalize LW (fun k => u256 (v.val[k]!)) = L
    rintro (⟨a0, a1⟩ | e) hps
    · obtain ⟨hF, g0, g1, ea0, ea1⟩ := hps
      bok
      step with Parser.ref_is_infinity_spec a0 as ⟨b0, hb0⟩
      split
      · rename_i hb'
        rw [foldErr_inf hF g0 g1 (Or.inl (ea0 ▸ hb0.mp hb'))]
        simp [refErr]
      · rename_i hb'
        step with Parser.ref_is_infinity_spec a1 as ⟨b1, hb1⟩
        split
        · rename_i hb''
          rw [foldErr_inf hF g0 g1 (Or.inr (ea1 ▸ hb1.mp hb''))]
          simp [refErr]
        · rename_i hb''
          have n0 : P0 L ≠ Z64 := fun h => hb' (hb0.mpr (ea0.trans h))
          have n1 : P1 L ≠ Z64 := fun h => hb'' (hb1.mpr (ea1.trans h))
          rw [foldErr_none hF g0 g1 n0 n1]
          apply spec_bind (ref_separator_spec hl a0 a1 p0 p1 (room_le hr (by omega)))
          rintro ⟨u, hl1⟩ ⟨hu, D, hD, s1⟩
          have r1 := room_step hr s1 (by simp) le_rfl (by omega) (by omega) (by omega)
          simp only [host_log.HostLog.mul_u256]
          step with host_words_spec u as ⟨w, hw⟩
          step with mul_words_spec hl1 p0 w (room_le r1 (by omega)) as ⟨m0, hl2, hm0, s2⟩
          have r2 := room_step r1 s2 (by simp) (by omega) le_rfl (by omega) (by omega)
          step with add_points_spec hl2 m0 a0 (room_le r2 (by omega)) as ⟨f0, hl3, hf0, s3⟩
          have r3 := room_step r2 s3 (by simp) (by omega) le_rfl (by omega) (by omega)
          step with host_words_spec u as ⟨w', hw'⟩
          have ew : w' = w := words_ext _ _ (hw'.trans hw.symm)
          subst ew
          step with mul_words_spec hl3 p1 w' (room_le r3 (by omega)) as ⟨m1, hl4, hm1, s4⟩
          have r4 := room_step r3 s4 (by simp) (by omega) le_rfl (by omega) (by omega)
          step with add_points_spec hl4 m1 a1 (room_le r4 (by omega)) as ⟨f1, hl5, hf1, s5⟩
          have e1 := step_ans s1; have e2 := step_ans s2; have e3 := step_ans s3
          have e4 := step_ans s4
          have u1 := step_pts s1; have u2 := step_pts s2; have u3 := step_pts s3
          have u4 := step_pts s4
          have v1 : hl1.points_used.val = hl.points_used.val := by omega
          have v2 : hl2.points_used.val = hl.points_used.val + 1 := by omega
          have v3 : hl3.points_used.val = hl.points_used.val + 2 := by omega
          have v4 : hl4.points_used.val = hl.points_used.val + 3 := by omega
          rw [e1, v1] at hm0
          rw [e2, e1, v2] at hf0
          rw [e3, e2, e1, v3] at hm1
          rw [e4, e3, e2, e1, v4] at hf1
          subst hm0 hf0 hm1 hf1
          refine ⟨_, rfl, D, w', a0, a1, rfl, ?_, by rw [hD, ea0, ea1], by rw [hw', hu],
            ea0, ea1⟩
          simpa using step_trans (step_trans (step_trans (step_trans s1 s2) s3) s4) s5
    · obtain ⟨pe, rfl, hpe⟩ := hps
      berr
      rw [hpe]
      exact ⟨rfl, trivial⟩

/-- An error of `foldErr` is one `refOut` keeps. -/
theorem refOut_refErr {bad : Slice (Array U8 64#usize)} {L : L8} {e : PE}
    (h : foldErr bad L = some e) :
    refOut (.Err (refErr e)) = some (.error e) := by
  rcases foldErr_three h with rfl | rfl | rfl <;> rfl

/-- Develop's `fold_and_check_pairing` from a log with room for six calls follows
`FoldPost`. -/
theorem ref_fold_spec (hl : HL) (v : Array U4 8#usize) (hv : ∀ k < 8, u256 (v.val[k]!) < r)
    (p0 p1 : Array U8 64#usize) (hr : Room hl 6) :
    reference_pairing.fold_and_check_pairing hl v p0 p1 ⦃ res hl' =>
      ∃ o, refOut res = some o ∧ FoldPost hl (∀ k < 8, (u256 (v.val[k]!) : F) = 0)
        (LW fun k => u256 (v.val[k]!)) p0 p1 o hl' ⦄ := by
  unfold reference_pairing.fold_and_check_pairing reference_pairing.pairing_check
  step with ref_fold_points_spec hl v hv p0 p1 (room_le hr (by omega)) as ⟨r, hl1, hpost1, hpost2⟩
  by_cases hd : ∀ k < 8, (u256 (v.val[k]!) : F) = 0
  · obtain ⟨rfl, rfl⟩ := hpost1 hd
    bok
    step with pairing_points_spec _ p0 p1 (room_le hr (by omega)) as ⟨e, hl2, he, s2⟩
    split <;> simp only [WP.spec_ok, uncurry'] <;>
      refine ⟨_, rfl, (foldPost_dflt hd).mpr ⟨?_, s2⟩⟩ <;> simp_all
  · have hpost := hpost2 hd
    generalize LW (fun k => u256 (v.val[k]!)) = L at hpost ⊢
    cases hE : foldErr hl.bad L with
    | some e =>
      rw [hE] at hpost
      obtain ⟨rfl, rfl⟩ := hpost
      berr
      exact ⟨_, refOut_refErr hE, (foldPost_ndflt hd).mpr (by rw [hE]; exact ⟨rfl, rfl⟩)⟩
    | none =>
      rw [hE] at hpost
      obtain ⟨⟨f0, f1⟩, rfl, hF⟩ := hpost
      bok
      have r1 : Room hl1 1 := by
        obtain ⟨_, _, _, _, _, s, _⟩ := hF
        exact room_after (k := 5) hr s (by simp) (by omega) (by omega) (by omega) (by omega)
      step with pairing_points_spec hl1 f0 f1 r1 as ⟨e, hl2, he, s2⟩
      obtain ⟨hbe, C, hC, hs⟩ := folded_post hF s2
      split <;> simp only [WP.spec_ok, uncurry'] <;>
        exact ⟨_, rfl, (foldPost_ndflt hd).mpr (by rw [hE]; exact ⟨by simp_all, C, hC, hs⟩)⟩

end Fold
