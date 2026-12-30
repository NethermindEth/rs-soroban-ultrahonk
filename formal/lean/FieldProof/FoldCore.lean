import FieldProof.FoldModel
/-! The fold of `ultrahonk_core::pairing` on the recording host: it follows `FoldPost` from any
log with room for six calls. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

open Parser (L8 lim Fit Good P0 P1 Z64 PE)
open Sumcheck (F fv pv)
open Rel.Core (FV)

abbrev HI := host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64
abbrev HLC := host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64

/-- The core's result as the model's. -/
def coreOut : core.result.Result Bool PE → Except PE Bool
  | .Ok b => .ok b
  | .Err e => .error e

/-- `pairing_points_are_default` tests every limb for zero. -/
theorem core_default_spec (obj : Array Sumcheck.Round.A9 8#usize)
    (hv : ∀ k < 8, Valid (obj.val[k]!)) :
    ultrahonk_core.pairing.pairing_points_are_default obj ⦃ b =>
      (b = true ↔ ∀ k < 8, fv (obj.val[k]!) = 0) ⦄ := by
  unfold ultrahonk_core.pairing.pairing_points_are_default
    ultrahonk_core.pairing.pairing_points_are_default_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => 8 - i.val)
    (inv := fun (i : Usize) => i.val ≤ 8 ∧ ∀ k < i.val, fv (obj.val[k]!) = 0)
  · rintro i ⟨hi, hz⟩
    unfold ultrahonk_core.pairing.pairing_points_are_default_loop.body
    simp only [ultrahonk_core.types.PAIRING_POINTS_SIZE]
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨f, hf⟩
      have hf' : f = obj.val[i.val]! := by rw [hf, getElem!_pos]
      step with Sumcheck.Round.fr_is_zero f (hf' ▸ hv i.val hi8) as ⟨b, hb⟩
      split
      · step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        by_cases hki : k < i.val
        · exact hz k hki
        · rw [show k = i.val by omega, ← hf']; exact hb.mp (by assumption)
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro h
        have := hb.mpr (by rw [hf']; exact h i.val hi8)
        simp_all
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok, true_iff]
      intro k hk; exact hz k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `limb_words` holds the canonical bytes of every limb. -/
theorem limb_words_spec (obj : Array Sumcheck.Round.A9 8#usize)
    (hv : ∀ k < 8, Valid (obj.val[k]!)) :
    ultrahonk_core.pairing.limb_words obj ⦃ W => W = LW fun k => (fv (obj.val[k]!)).val ⦄ := by
  unfold ultrahonk_core.pairing.limb_words ultrahonk_core.pairing.limb_words_loop
  refine spec_mono (P₀ := fun W => ∀ k < 8, (lim W k).val = Tx.be32 (fv (obj.val[k]!)).val)
    ?_ fun W hW => lw_eq W _ hW
  apply loop.spec_decr_nat
    (measure := fun (s : Array (Array U8 32#usize) 8#usize × Usize) => 8 - s.2.val)
    (inv := fun (s : Array (Array U8 32#usize) 8#usize × Usize) => s.2.val ≤ 8 ∧
      ∀ k < s.2.val, (lim s.1 k).val = Tx.be32 (fv (obj.val[k]!)).val)
  · rintro ⟨W, i⟩ ⟨hi, hw⟩
    unfold ultrahonk_core.pairing.limb_words_loop.body
    simp only [ultrahonk_core.types.PAIRING_POINTS_SIZE]
    dsimp only at hi hw ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨f, hf⟩
      have hf' : f = obj.val[i.val]! := by rw [hf, getElem!_pos]
      step with Tx.to_bytes_spec f (fv f) ⟨hf' ▸ hv i.val hi8, rfl⟩ as ⟨a, ha⟩
      step as ⟨W1, hW1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, fun k hk => ?_, by scalar_tac⟩
      simp only [lim] at hw ⊢
      rw [hW1]
      by_cases hki : k = i.val
      · rw [hki, Tx.get_set_eq _ _ _ (by simp; omega), ha, hf']
      · rw [Tx.get_set_ne _ _ _ _ hki]; exact hw k (by omega)
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok]
      intro k hk; exact hw k (by omega)
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- The recording host's infinity test: the point's bytes are zero. -/
theorem hl_inf_spec (hl : HL) (p : host_log.Bytes64) :
    HLC.is_infinity hl p ⦃ b => (b = true ↔ p.val = Z64) ⦄ := by
  simp only [host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.is_infinity]
  apply spec_mono (Parser.same_point_spec _ _)
  intro b hb
  rw [hb]; simp [Z64, Array.repeat]

/-- The core's Keccak call through the recording host logs the bytes of `data`. -/
theorem hi_keccak_spec (hl : HL) (data : Slice U8) (hr : Room hl 1) :
    HI.keccak hl data ⦃ d hl' => d = dAt hl.answers.digests hl.digests_used.val ∧
      ∃ D : alloc.vec.Vec U8, D.val = data.val ∧ Step hl hl' [.Keccak D] 1 0 0 ⦄ := by
  simp only [host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.keccak]
  step with Tx.extend_spec (alloc.vec.Vec.new U8) data (by simp) as ⟨v, hv⟩
  apply spec_mono (keccak_vec_spec hl v hr)
  rintro ⟨d, hl'⟩ ⟨hd, hs⟩
  exact ⟨hd, v, by simpa using hv, hs⟩

theorem set_app {α : Type} (A B X : List α) (i : ℕ) (hi : A.length = i)
    (h : X.length ≤ B.length) : (A ++ B).setSlice! i X = A ++ X ++ B.drop X.length := by
  subst hi
  unfold List.setSlice!
  have hn : min X.length ((A ++ B).length - A.length) = X.length := by simp; omega
  simp only [hn, List.take_left', List.take_length, List.drop_append]
  simp

/-- Four 64-byte copies into 256 zero bytes, in order, give their concatenation. -/
theorem set4 (q0 q1 p0 p1 : List U8) (h0 : q0.length = 64) (h1 : q1.length = 64)
    (h2 : p0.length = 64) (h3 : p1.length = 64) :
    ((((List.replicate 256 0#u8).setSlice! 0 q0).setSlice! 64 q1).setSlice! 128 p0).setSlice!
      192 p1 = q0 ++ q1 ++ p0 ++ p1 := by
  rw [← List.nil_append (List.replicate 256 0#u8), set_app [] _ q0 0 rfl (by
      simp only [List.length_replicate, h0]; omega)]
  simp only [h0, List.drop_replicate, List.nil_append, Nat.reduceSub]
  rw [set_app q0 _ q1 64 h0 (by simp only [List.length_replicate, h1]; omega)]
  simp only [h1, List.drop_replicate, Nat.reduceSub]
  rw [set_app (q0 ++ q1) _ p0 128 (by simp only [List.length_append, h0, h1])
      (by simp only [List.length_replicate, h2]; omega)]
  simp only [h2, List.drop_replicate, Nat.reduceSub]
  rw [set_app (q0 ++ q1 ++ p0) _ p1 192 (by simp only [List.length_append, h0, h1, h2])
      (by simp only [List.length_replicate, h3]; omega)]
  simp only [h3, List.drop_replicate, Nat.reduceSub, List.replicate_zero, List.append_nil]

/-- `recursion_separator` hashes the four points in order and reduces the digest. -/
theorem core_separator_spec (hl : HL) (q0 q1 p0 p1 : Array U8 64#usize) (hr : Room hl 1) :
    ultrahonk_core.pairing.recursion_separator HI hl q0 q1 p0 p1 ⦃ f hl' =>
      FV f (Consistency.Core.beNum (dAt hl.answers.digests hl.digests_used.val) : F) ∧
      ∃ D : alloc.vec.Vec U8, D.val = q0.val ++ q1.val ++ p0.val ++ p1.val ∧
        Step hl hl' [.Keccak D] 1 0 0 ⦄ := by
  unfold ultrahonk_core.pairing.recursion_separator
  simp only [host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.point_bytes,
    ultrahonk_core.pairing.recursion_separator.G]
  step*
  have hi : i.val = 128 := by rw [i_post]
  have hi1 : i1.val = 192 := by rw [i1_post]
  have e : s12.val = q0.val ++ q1.val ++ p0.val ++ p1.val := by
    rw [s12_post, Array.val_to_slice, s9_post2, s11_post, s10_post, Array.val_to_slice,
      s6_post2, s8_post, s7_post, Array.val_to_slice, s3_post2, s5_post, s4_post,
      Array.val_to_slice, s_post2, s2_post, s1_post, Array.val_to_slice, Array.repeat_val, hi,
      hi1]
    exact set4 _ _ _ _ (by simp) (by simp) (by simp) (by simp)
  apply spec_bind (hi_keccak_spec hl s12 hr)
  rintro ⟨d, hl1⟩ ⟨hd, D, hD, hs⟩
  step with PublicInputs.from_array_v d as ⟨f, hf⟩
  exact ⟨hd ▸ hf, D, hD.trans e, hs⟩

/-- The scalar the core sends: the words of the digest modulo `r`. -/
theorem core_scalar_spec (hl : HL) (c : Array U32 9#usize) (hc : Valid c)
    (d : Array U8 32#usize) (hpv : pv c = (Consistency.Core.beNum d : F)) :
    HI.scalar hl c ⦃ s => wsum s = Consistency.Core.beNum d % r ⦄ := by
  simp only [host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.scalar]
  apply spec_mono (plain_to_words_spec c hc)
  intro w hw
  rw [hw]
  have : ((value c : ℕ) : F) = ((Consistency.Core.beNum d : ℕ) : F) := by
    rw [← hpv]; rfl
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp this

theorem hi_mul_spec (hl : HL) (p : Array U8 64#usize) (w : Array U64 4#usize) (hr : Room hl 1) :
    host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_mul hl p w ⦃ q hl' =>
      q = pAt hl.answers.points hl.points_used.val ∧
      Step hl hl' [host_log.Call.G1Mul p w] 0 1 0 ⦄ := by
  unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_mul
  apply spec_bind (mul_words_spec hl p w hr)
  rintro ⟨q, hl'⟩ h
  simpa using h

theorem hi_add_spec (hl : HL) (a b : Array U8 64#usize) (hr : Room hl 1) :
    host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_add hl a b ⦃ q hl' =>
      q = pAt hl.answers.points hl.points_used.val ∧
      Step hl hl' [host_log.Call.G1Add a b] 0 1 0 ⦄ := by
  unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.g1_add
  apply spec_bind (add_points_spec hl a b hr)
  rintro ⟨q, hl'⟩ h
  simpa using h

/-- `fold_pairing_points` from a log with room for five calls: the error of `foldErr` with no
call, or the two sums of `Folded`. -/
theorem core_fold_points_spec (hl : HL) (obj : Array Sumcheck.Round.A9 8#usize)
    (hv : ∀ k < 8, Valid (obj.val[k]!)) (p0 p1 : Array U8 64#usize) (hr : Room hl 5) :
    ultrahonk_core.pairing.fold_pairing_points HI hl obj p0 p1 ⦃ res hl' =>
      match foldErr hl.bad (LW fun k => (fv (obj.val[k]!)).val) with
      | some e => res = .Err e ∧ hl' = hl
      | none => ∃ f, res = .Ok f ∧ Folded hl (LW fun k => (fv (obj.val[k]!)).val) p0 p1 f hl' ⦄ := by
  unfold ultrahonk_core.pairing.fold_pairing_points
  step with limb_words_spec obj hv as ⟨W, hW⟩
  subst hW
  generalize LW (fun k => (fv (obj.val[k]!)).val) = L
  have hpp : ultrahonk_core.proof.pairing_points HI.proofCurveInst hl L =
      ultrahonk_core.proof.pairing_points Parser.HC hl L := rfl
  rw [hpp]
  apply spec_bind (Parser.pairing_points_spec hl L)
  rintro (ps | e) hps
  · obtain ⟨hF, g0, g1, e0, e1⟩ := hps
    bok
    step as ⟨a0, ha0⟩
    step as ⟨a1, ha1⟩
    have ea0 : a0.val = P0 L := by rw [ha0, ← getElem!_pos]; exact e0
    have ea1 : a1.val = P1 L := by rw [ha1, ← getElem!_pos]; exact e1
    step with hl_inf_spec hl a0 as ⟨b0, hb0⟩
    split
    · rename_i hb
      rw [foldErr_inf hF g0 g1 (Or.inl (ea0 ▸ hb0.mp hb))]
      simp
    · rename_i hb
      step with hl_inf_spec hl a1 as ⟨b1, hb1⟩
      split
      · rename_i hb'
        rw [foldErr_inf hF g0 g1 (Or.inr (ea1 ▸ hb1.mp hb'))]
        simp
      · rename_i hb'
        have n0 : P0 L ≠ Z64 := fun h => hb (hb0.mpr (ea0.trans h))
        have n1 : P1 L ≠ Z64 := fun h => hb' (hb1.mpr (ea1.trans h))
        rw [foldErr_none hF g0 g1 n0 n1]
        apply spec_bind (core_separator_spec hl a0 a1 p0 p1 (room_le hr (by omega)))
        rintro ⟨f, hl1⟩ ⟨hf, D, hD, s1⟩
        have r1 := room_step hr s1 (by simp) le_rfl (by omega) (by omega) (by omega)
        step with Sumcheck.Loop.to_plain_spec f hf.1 as ⟨c, hc, hpv⟩
        step with core_scalar_spec hl1 c hc _ (hpv.trans hf.2) as ⟨w, hw⟩
        step with hi_mul_spec hl1 p0 w (room_le r1 (by omega)) as ⟨m0, hl2, hm0, s2⟩
        have r2 := room_step r1 s2 (by simp) (by omega) le_rfl (by omega) (by omega)
        step with hi_add_spec hl2 m0 a0 (room_le r2 (by omega)) as ⟨f0, hl3, hf0, s3⟩
        have r3 := room_step r2 s3 (by simp) (by omega) le_rfl (by omega) (by omega)
        step with hi_mul_spec hl3 p1 w (room_le r3 (by omega)) as ⟨m1, hl4, hm1, s4⟩
        have r4 := room_step r3 s4 (by simp) (by omega) le_rfl (by omega) (by omega)
        step with hi_add_spec hl4 m1 a1 (room_le r4 (by omega)) as ⟨f1, hl5, hf1, s5⟩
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
        refine ⟨_, rfl, D, w, a0, a1, rfl, ?_, by rw [hD, ea0, ea1], hw, ea0, ea1⟩
        simpa using step_trans (step_trans (step_trans (step_trans s1 s2) s3) s4) s5
  · berr
    rw [foldErr_read hps]
    simp

/-- The core's `fold_and_check_pairing` from a log with room for six calls follows
`FoldPost`. -/
theorem core_fold_spec (hl : HL) (obj : Array Sumcheck.Round.A9 8#usize)
    (hv : ∀ k < 8, Valid (obj.val[k]!)) (p0 p1 : Array U8 64#usize) (hr : Room hl 6) :
    ultrahonk_core.pairing.fold_and_check_pairing HI hl obj p0 p1 ⦃ res hl' =>
      FoldPost hl (∀ k < 8, fv (obj.val[k]!) = 0) (LW fun k => (fv (obj.val[k]!)).val) p0 p1
        (coreOut res) hl' ⦄ := by
  unfold ultrahonk_core.pairing.fold_and_check_pairing
  step with core_default_spec obj hv as ⟨b, hb⟩
  simp only [host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.pairing_check]
  split
  · rename_i h
    step with pairing_points_spec hl p0 p1 (room_le hr (by omega)) as ⟨e, hl1, he, s1⟩
    rw [foldPost_dflt (hb.mp h)]
    exact ⟨by rw [he]; rfl, s1⟩
  · rename_i h
    have hd : ¬ ∀ k < 8, fv (obj.val[k]!) = 0 := fun h' => h (hb.mpr h')
    step with core_fold_points_spec hl obj hv p0 p1 (room_le hr (by omega)) as ⟨r, hl1, hpost⟩
    generalize LW (fun k => (fv (obj.val[k]!)).val) = L at hpost ⊢
    cases hE : foldErr hl.bad L with
    | some e =>
      rw [hE] at hpost
      obtain ⟨rfl, rfl⟩ := hpost
      berr
      exact (foldPost_ndflt hd).mpr (by rw [hE]; exact ⟨rfl, rfl⟩)
    | none =>
      rw [hE] at hpost
      obtain ⟨⟨f0, f1⟩, rfl, hF⟩ := hpost
      bok
      have r1 : Room hl1 1 := by
        obtain ⟨_, _, _, _, _, s, _⟩ := hF
        exact room_after (k := 5) hr s (by simp) (by omega) (by omega) (by omega) (by omega)
      step with pairing_points_spec hl1 f0 f1 r1 as ⟨e, hl2, he, s2⟩
      obtain ⟨hbe, C, hC, hs⟩ := folded_post hF s2
      exact (foldPost_ndflt hd).mpr (by rw [hE]; exact ⟨by rw [he, hbe]; rfl, C, hC, hs⟩)

end Fold
