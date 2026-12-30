import FieldProof.ClaimsVerifySumcheck
import FieldProof.BatchInverse
import FieldProof.TranscriptBytes
/-! What develop's whole `verify_sumcheck` in `src/reference_sumcheck.rs` computes, in the
field: the round loop with its decoded constants and batch inversion, the relations, the Libra
adjustment and the final check. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Stage

open Sumcheck.Loop
open Claims (U4)
open Rel (RV)
open BatchInverse (fa aset_ne aset_eq idx')
open Consistency.Core (beNum)

/-! ### The constants -/

/-- `bary N k` as an integer. -/
theorem bary_int (N k : ℕ) :
    bary N k = ((∏ j ∈ (Finset.range N).erase k, ((k : ℤ) - j) : ℤ) : F) := by
  unfold bary; push_cast; rfl

/-- `n % r` is the integer `z` in the field when `r` divides their difference. -/
theorem mod_eq_int (n : ℕ) (z : ℤ) (h : (r : ℤ) ∣ z - n) : ((n % r : ℕ) : F) = (z : F) := by
  rw [cast_mod, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact h

set_option maxRecDepth 20000 in
/-- `BARY_BYTES[k]` encodes `bary 8 k`. -/
theorem bary_bytes (k : ℕ) (hk : k < 8) :
    ((beNum (reference_sumcheck.BARY_BYTES.val[k]!) % r : ℕ) : F) = bary 8 k := by
  rw [bary_int]
  apply mod_eq_int
  unfold reference_sumcheck.BARY_BYTES r
  interval_cases k <;> decide +kernel

set_option maxRecDepth 20000 in
/-- `ZK_BARY_BYTES[k]` encodes `bary 9 k`. -/
theorem zk_bary_bytes (k : ℕ) (hk : k < 9) :
    ((beNum (reference_sumcheck.ZK_BARY_BYTES.val[k]!) % r : ℕ) : F) = bary 9 k := by
  rw [bary_int]
  apply mod_eq_int
  unfold reference_sumcheck.ZK_BARY_BYTES r
  interval_cases k <;> decide +kernel

/-- `decode` of bytes that encode `v`. -/
theorem decode_RV (w : Array U8 32#usize) (v : F) (h : ((beNum w % r : ℕ) : F) = v) :
    reference_transcript.decode w ⦃ z => RV z v ⦄ :=
  spec_mono (Tx.decode_spec w) fun z hz => by
    rw [RV, hz]; exact ⟨Claims.lt_r_of_mod _, h⟩

/-- `denominators` holds `bary 8`. -/
theorem denominators_spec :
    reference_sumcheck.denominators ⦃ a => ∀ k < 8, RV (a.val[k]!) (bary 8 k) ⦄ := by
  unfold reference_sumcheck.denominators reference_sumcheck.denominators_loop
  step with Claims.zero_spec as ⟨z, _⟩
  apply loop.spec_decr_nat (measure := fun s => 8 - s.2.val)
    (inv := fun s => s.2.val ≤ 8 ∧ ∀ k < s.2.val, RV (s.1.val[k]!) (bary 8 k))
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold reference_sumcheck.denominators_loop.body
    dsimp only at hi ha ⊢
    split
    · have hi8 : i.val < 8 := by scalar_tac
      step as ⟨w, hw⟩
      have hw := idx' _ i.val w (by scalar_tac) hw
      step with decode_RV w _ (hw ▸ bary_bytes i.val hi8) as ⟨d, hd⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [ha1]
      by_cases e : k = i.val
      · subst e; rw [aset_eq _ _ _ (by scalar_tac)]; exact hd
      · rw [aset_ne _ _ _ _ e]; exact ha k (by omega)
    · have : i.val = 8 := by scalar_tac
      simp only [spec_ok]
      rwa [this] at ha
  · simp

/-- `zk_denominators` holds `bary 9`. -/
theorem zk_denominators_spec :
    reference_sumcheck.zk_denominators ⦃ a => ∀ k < 9, RV (a.val[k]!) (bary 9 k) ⦄ := by
  unfold reference_sumcheck.zk_denominators reference_sumcheck.zk_denominators_loop
  step with Claims.zero_spec as ⟨z, _⟩
  apply loop.spec_decr_nat (measure := fun s => 9 - s.2.val)
    (inv := fun s => s.2.val ≤ 9 ∧ ∀ k < s.2.val, RV (s.1.val[k]!) (bary 9 k))
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold reference_sumcheck.zk_denominators_loop.body
    dsimp only at hi ha ⊢
    split
    · have hi9 : i.val < 9 := by scalar_tac
      step as ⟨w, hw⟩
      have hw := idx' _ i.val w (by scalar_tac) hw
      step with decode_RV w _ (hw ▸ zk_bary_bytes i.val hi9) as ⟨d, hd⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [ha1]
      by_cases e : k = i.val
      · subst e; rw [aset_eq _ _ _ (by scalar_tac)]; exact hd
      · rw [aset_ne _ _ _ _ e]; exact ha k (by omega)
    · have : i.val = 9 := by scalar_tac
      simp only [spec_ok]
      rwa [this] at ha
  · simp

/-- `domain_points` holds `0..9`. -/
theorem domain_points_spec :
    reference_sumcheck.domain_points ⦃ a => ∀ k : ℕ, k < 9 → RV (a.val[k]!) (k : F) ⦄ := by
  unfold reference_sumcheck.domain_points reference_sumcheck.domain_points_loop
  step with Claims.zero_spec as ⟨z, _⟩
  apply loop.spec_decr_nat (measure := fun s => 9 - s.2.val)
    (inv := fun s => s.2.val ≤ 9 ∧ ∀ k : ℕ, k < s.2.val → RV (s.1.val[k]!) (k : F))
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold reference_sumcheck.domain_points_loop.body
    dsimp only at hi ha ⊢
    split
    · have hi9 : i.val < 9 := by scalar_tac
      step as ⟨c, hc⟩
      step with Library.from_u32_spec c as ⟨d, hd⟩
      have hcv : c.val = i.val := by
        rw [hc]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [ha1]
      by_cases e : k = i.val
      · subst e
        rw [aset_eq _ _ _ (by scalar_tac), RV, hd, hcv]
        exact ⟨by unfold r; omega, rfl⟩
      · rw [aset_ne _ _ _ _ e]; exact ha k (by omega)
    · have : i.val = 9 := by scalar_tac
      simp only [spec_ok]
      rwa [this] at ha
  · simp

/-! ### One round -/

/-- `from_u32 1` is one. -/
theorem one_RV : crypto_bigint.uint.from.Uint.from_u32 4#usize 1#u32 ⦃ z => RV z 1 ⦄ :=
  spec_mono one_F fun _ h => h

/-- What a function returns that gives the model value `m`, or `SumcheckFailed` for `none`. -/
def Returns {α β : Type} (P : α → β → Prop) (m : Option β)
    (res : core.result.Result α reference_error.VerifyError) : Prop :=
  match res with
  | .Ok a => ∃ b, m = some b ∧ P a b
  | .Err e => e = .SumcheckFailed ∧ m = none

/-- The first loop of `compute_next_target_sum`: `B(u)` and the scaled denominators. -/
theorem next_loop0_spec {N : Usize} (u b0 : U4) (d p s0 : Array U4 N) (x : F)
    (hu : RV u x) (hb : RV b0 1) (hd : ∀ k < N.val, RV (d.val[k]!) (bary N.val k))
    (hp : ∀ k : ℕ, k < N.val → RV (p.val[k]!) (k : F)) :
    reference_sumcheck.compute_next_target_sum_loop0 u d p s0 b0 0#usize ⦃ s b =>
      RV b (∏ k ∈ Finset.range N.val, (x - k)) ∧
      ∀ k < N.val, RV (s.val[k]!) (bary N.val k * (x - k)) ⦄ := by
  unfold reference_sumcheck.compute_next_target_sum_loop0
  apply loop.spec_decr_nat (measure := fun s => N.val - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ N.val ∧ RV s.2.1 (∏ k ∈ Finset.range s.2.2.val, (x - k)) ∧
      ∀ k < s.2.2.val, RV (s.1.val[k]!) (bary N.val k * (x - k)))
  · rintro ⟨s, b, i⟩ ⟨hi, hb, hs⟩
    unfold reference_sumcheck.compute_next_target_sum_loop0.body
    dsimp only at hi hb hs ⊢
    split
    · have hiN : i.val < N.val := by scalar_tac
      step as ⟨pi, hpi⟩
      have hpi := idx' p i.val pi (by scalar_tac) hpi
      step with Rel.sub_rv u pi _ _ hu (hpi ▸ hp i.val hiN) as ⟨df, hdf⟩
      step with Rel.mul_rv b df _ _ hb hdf as ⟨b1, hb1⟩
      step as ⟨di, hdi⟩
      have hdi := idx' d i.val di (by scalar_tac) hdi
      step with Rel.mul_rv di df _ _ (hdi ▸ hd i.val hiN) hdf as ⟨sc, hsc⟩
      step as ⟨s1, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [hi1, Finset.prod_range_succ]; exact hb1, fun k hk => ?_, by omega⟩
      rw [hs1]
      by_cases e : k = i.val
      · subst e; rw [aset_eq _ _ _ hiN]; exact hsc
      · rw [aset_ne _ _ _ _ e]; exact hs k (by omega)
    · have : i.val = N.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hb hs
      exact ⟨hb, hs⟩
  · exact ⟨by simp, by simpa using hb, fun k hk => by simp at hk⟩

/-- The second loop of `compute_next_target_sum`: the sum of `y k` times inverse `k`. -/
theorem next_loop1_spec {N : Usize} (y w : Array U4 N) (z : U4) (W : ℕ → F) (hz : RV z 0)
    (hw : ∀ k < N.val, RV (w.val[k]!) (W k)) :
    reference_sumcheck.compute_next_target_sum_loop1 y w z 0#usize ⦃ a =>
      RV a (∑ k ∈ Finset.range N.val, fa y k * W k) ⦄ := by
  unfold reference_sumcheck.compute_next_target_sum_loop1
  apply loop.spec_decr_nat (measure := fun s => N.val - s.2.val)
    (inv := fun s => s.2.val ≤ N.val ∧ RV s.1 (∑ k ∈ Finset.range s.2.val, fa y k * W k))
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold reference_sumcheck.compute_next_target_sum_loop1.body
    dsimp only at hi ha ⊢
    split
    · have hiN : i.val < N.val := by scalar_tac
      step as ⟨yi, hyi⟩
      have hyi := idx' y i.val yi (by scalar_tac) hyi
      step as ⟨wi, hwi⟩
      have hwi := idx' w i.val wi (by scalar_tac) hwi
      step with BatchInverse.mul_RV yi wi (fa y i.val) (W i.val) (by rw [hyi]; rfl)
        (hwi ▸ (hw i.val hiN).2) as ⟨m, hm⟩
      step with Rel.add_rv a m _ _ ha hm as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      exact ⟨by omega, by rw [hi1, Finset.sum_range_succ]; exact ha1, by omega⟩
    · have : i.val = N.val := by scalar_tac
      simp only [spec_ok]
      rwa [this] at ha
  · exact ⟨by simp, by simpa using hz⟩

/-- develop's `compute_next_target_sum` is `naiveNext`, and fails when it is `none`. -/
theorem next_target_spec {N : Usize} (y : Array U4 N) (u : U4) (d p : Array U4 N) (x : F)
    (hu : RV u x) (hd : ∀ k < N.val, RV (d.val[k]!) (bary N.val k))
    (hp : ∀ k : ℕ, k < N.val → RV (p.val[k]!) (k : F)) :
    reference_sumcheck.compute_next_target_sum y u d p ⦃ res =>
      Returns RV (naiveNext N.val (fa y) x) res ⦄ := by
  unfold reference_sumcheck.compute_next_target_sum
  step with Claims.zero_spec as ⟨z, hz⟩
  have hz0 : RV z 0 := by rw [RV, hz]; exact ⟨Nat.pos_of_ne_zero Library.r_pos, by simp⟩
  step with one_RV as ⟨o, ho⟩
  apply spec_bind (next_loop0_spec u o d p _ x hu ho hd hp)
  rintro ⟨s, b⟩ ⟨hb, hs⟩
  apply spec_bind (BatchInverse.batch_inverse_spec s _ N le_rfl fun k hk => (hs k hk).1)
  rintro ⟨g, w⟩ ⟨hg, hw⟩
  have hfa : ∀ k < N.val, fa s k = bary N.val k * (x - k) := fun k hk => (hs k hk).2
  simp only [uncurry_apply_pair]
  split
  · rename_i hgt
    have hnz := hg.mp hgt
    have hw := hw hgt
    step with next_loop1_spec y w z (fun k => (bary N.val k * (x - k))⁻¹) hz0
      (fun k hk => hfa k hk ▸ hw k hk) as ⟨a, ha⟩
    step with Rel.mul_rv b a _ _ hb ha as ⟨t, ht⟩
    refine ⟨_, ?_, ht⟩
    unfold naiveNext
    rw [ite_eq_right]
    rintro ⟨k, hk, e⟩
    exact hnz k hk ((hfa k hk).trans e)
  · rename_i hgf
    simp only [spec_ok]
    refine ⟨rfl, ?_⟩
    unfold naiveNext
    rw [ite_eq_left]
    by_contra hc
    exact hgf (hg.mpr fun k hk e => hc ⟨k, hk, (hfa k hk).symm.trans e⟩)

/-! ### The rounds -/

/-- The Libra challenge of `tp`. -/
def lcR (tp : reference_transcript.Transcript) : Option F :=
  tp.libra_challenge.map fun c => (u256 c : F)

/-- The Libra sum of `proof` (zero without ZK). -/
def lsR (proof : reference_transcript.Proof) : F :=
  match proof.zk with
  | none => 0
  | some z => (u256 z.libra_sum : F)

/-- The Libra evaluation of `proof` (zero without ZK). -/
def leR (proof : reference_transcript.Proof) : F :=
  match proof.zk with
  | none => 0
  | some z => (u256 z.libra_evaluation : F)

/-- The round model over the reference's inputs. -/
def MR (proof : reference_transcript.Proof) (tp : reference_transcript.Transcript) (n : ℕ) :
    Option (F × F) :=
  roundsModel (width (lcR tp).isSome) (Yr proof.sumcheck_univariates)
    (Ur tp.sumcheck_u_challenges) (Ur tp.gate_challenges) (t0 (lsR proof) (lcR tp)) n

/-- The inputs of develop's sumcheck are below `r`, and the proof and the challenges have the
same flavour. -/
structure RefIns (proof : reference_transcript.Proof) (tp : reference_transcript.Transcript) :
    Prop where
  rows : ∀ i < 25, ∀ k < 9, u256 ((proof.sumcheck_univariates.val[i]!).val[k]!) < r
  e : ∀ k < 41, u256 (proof.sumcheck_evaluations.val[k]!) < r
  u : ∀ i < 25, u256 (tp.sumcheck_u_challenges.val[i]!) < r
  g : ∀ i < 25, u256 (tp.gate_challenges.val[i]!) < r
  al : ∀ k < 30, u256 (tp.alphas.val[k]!) < r
  rp : u256 tp.rel_params.eta < r ∧ u256 tp.rel_params.rom_logup_gamma < r ∧
    u256 tp.rel_params.beta < r ∧ u256 tp.rel_params.gamma < r ∧
    u256 tp.rel_params.public_inputs_delta < r
  zk : proof.zk.isSome = tp.libra_challenge.isSome

/-- The value of a pair of reference numbers. -/
def RV2 (a : U4 × U4) (b : F × F) : Prop := RV a.1 b.1 ∧ RV a.2 b.2

/-- develop's loop over the rounds follows the round model. -/
theorem rounds_loop_spec (proof : reference_transcript.Proof)
    (tp : reference_transcript.Transcript) (h : RefIns proof tp)
    (zk : Option (reference_transcript.ZkProof × U4)) (hzk : zk.isSome = (lcR tp).isSome)
    (n : Usize) (hn : n.val ≤ 25) (p9 : Array U4 9#usize) (p8 d8 : Array U4 8#usize)
    (d9 : Array U4 9#usize) (hp9 : ∀ k : ℕ, k < 9 → RV (p9.val[k]!) (k : F))
    (hp8 : ∀ k : ℕ, k < 8 → RV (p8.val[k]!) (k : F)) (hd8 : ∀ k < 8, RV (d8.val[k]!) (bary 8 k))
    (hd9 : ∀ k < 9, RV (d9.val[k]!) (bary 9 k)) (t p : U4)
    (h0 : RV t (t0 (lsR proof) (lcR tp))) (hp : RV p 1) :
    reference_sumcheck.verify_rounds_loop proof tp zk n p9 p8 d8 d9 t p 0#usize ⦃ res =>
      Returns RV2 (MR proof tp n.val) res ⦄ := by
  unfold reference_sumcheck.verify_rounds_loop
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ n.val ∧
      ∃ b, MR proof tp st.2.2.val = some b ∧ RV2 (st.1, st.2.1) b)
  · rintro ⟨t, p, i⟩ ⟨hi, ⟨tv, pv⟩, hM, ht, hp⟩
    unfold reference_sumcheck.verify_rounds_loop.body
    dsimp only at hi hM ht hp ⊢
    have hstep : MR proof tp (i.val + 1) = roundStep (width (lcR tp).isSome)
        (Yr proof.sumcheck_univariates i.val) (Ur tp.sumcheck_u_challenges i.val)
        (Ur tp.gate_challenges i.val) (some (tv, pv)) := by
      rw [← hM]; rfl
    split
    · have hi25 : i.val < 25 := by scalar_tac
      have hnone : MR proof tp (i.val + 1) = none → MR proof tp n.val = none := fun hh =>
        roundsModel_none _ _ _ _ _ _ _ hh (by scalar_tac)
      step as ⟨row, erow⟩
      have erow := idx' _ i.val row (by scalar_tac) erow
      have hrv : ∀ k < 9, u256 (row.val[k]!) < r := fun k hk => erow ▸ h.rows i.val hi25 k hk
      step as ⟨uu, euu⟩
      have euu := idx' _ i.val uu (by scalar_tac) euu
      step as ⟨gg, egg⟩
      have egg := idx' _ i.val gg (by scalar_tac) egg
      have hY : Yr proof.sumcheck_univariates i.val = fa row := by
        funext k; rw [Yr, fa, erow]
      have hu : RV uu (Ur tp.sumcheck_u_challenges i.val) := by
        rw [euu]; exact ⟨h.u i.val hi25, rfl⟩
      have hg : RV gg (Ur tp.gate_challenges i.val) := by
        rw [egg]; exact ⟨h.g i.val hi25, rfl⟩
      step with ref_sum_matches_spec row t hrv ht.1 as ⟨b, hb⟩
      split
      · rename_i hbt
        have hsum : Yr proof.sumcheck_univariates i.val 0 +
            Yr proof.sumcheck_univariates i.val 1 = tv := by
          rw [hY, ← ht.2]; exact hb.mp hbt
        apply spec_bind (Pₘ := Returns RV (naiveNext (width (lcR tp).isSome)
          (Yr proof.sumcheck_univariates i.val) (Ur tp.sumcheck_u_challenges i.val)))
        · rw [hY]
          rcases zk with _ | z
          · rw [show (lcR tp).isSome = false from hzk.symm]
            show (do
              let a ← reference_sumcheck.first_eight row
              reference_sumcheck.compute_next_target_sum a uu d8 p8) ⦃ _ ⦄
            step with first_eight_spec row as ⟨a, ha⟩
            apply spec_mono (next_target_spec a uu d8 p8 _ hu hd8 hp8)
            intro res hres
            rw [show width false = 8 from rfl, naiveNext_congr 8 (fa row) (fa a) _ fun k hk => by
              rw [fa, fa, ha k hk]]
            exact hres
          · rw [show (lcR tp).isSome = true from hzk.symm]
            show reference_sumcheck.compute_next_target_sum row uu d9 p9 ⦃ _ ⦄
            exact next_target_spec row uu d9 p9 _ hu hd9 hp9
        intro next hnx
        unfold Returns at hnx
        rcases next with target | e
        · obtain ⟨t', hnv, ht'⟩ := hnx
          simp only
          step with ref_pow_spec gg p uu hg.1 hp.1 hu.1 as ⟨p1, hp1, ep1⟩
          step as ⟨i1, hi1⟩
          refine ⟨by scalar_tac,
            ⟨(_, powNext (u256 gg : F) (u256 p : F) (u256 uu : F)), ?_, ht', hp1, ep1⟩,
            by scalar_tac⟩
          rw [hi1, hstep, roundStep, ite_eq_left hsum, hnv, hg.2, hp.2, hu.2]
          rfl
        · obtain ⟨rfl, hnv⟩ := hnx
          simp only [spec_ok]
          refine ⟨rfl, hnone ?_⟩
          rw [hstep, roundStep, ite_eq_left hsum, hnv]; rfl
      · rename_i hbt
        simp only [spec_ok]
        refine ⟨rfl, hnone ?_⟩
        rw [hstep, roundStep, ite_eq_right]
        rw [hY, ← ht.2]; exact fun hh => hbt (hb.mpr hh)
    · have hin : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      exact ⟨_, hin ▸ hM, ht, hp⟩
  · exact ⟨by simp, _, rfl, h0, hp⟩

/-- The `zk` pair that `verify_sumcheck` builds. -/
def zkOf (proof : reference_transcript.Proof) (tp : reference_transcript.Transcript) :
    Option (reference_transcript.ZkProof × U4) :=
  match proof.zk, tp.libra_challenge with
  | some z, some c => some (z, c)
  | _, _ => none

/-- develop's `verify_rounds` follows the round model. -/
theorem verify_rounds_spec (proof : reference_transcript.Proof)
    (tp : reference_transcript.Transcript) (h : RefIns proof tp) (n : Usize)
    (hn : n.val ≤ 25) :
    reference_sumcheck.verify_rounds proof tp (zkOf proof tp) n ⦃ res =>
      Returns RV2 (MR proof tp n.val) res ⦄ := by
  unfold reference_sumcheck.verify_rounds
  step with one_RV as ⟨o, ho⟩
  step with domain_points_spec as ⟨p9, hp9⟩
  step with first_eight_spec p9 as ⟨p8, hp8⟩
  step with denominators_spec as ⟨d8, hd8⟩
  step with zk_denominators_spec as ⟨d9, hd9⟩
  have hp8' : ∀ k : ℕ, k < 8 → RV (p8.val[k]!) (k : F) := fun k hk => by
    rw [hp8 k hk]; exact hp9 k (by omega)
  have hzk := h.zk
  apply spec_bind (Pₘ := fun q => q.1 = zkOf proof tp ∧ RV q.2 (t0 (lsR proof) (lcR tp)))
  · unfold zkOf lsR lcR
    rcases hz : proof.zk with _ | z <;> rcases hc : tp.libra_challenge with _ | c <;>
      rw [hz, hc] at hzk <;> cases hzk
    · simp only
      step with Claims.zero_spec as ⟨z, hz⟩
      rw [RV, hz]; exact ⟨Nat.pos_of_ne_zero Library.r_pos, by simp [t0]⟩
    · simp only
      step with mul_mod_F c z.libra_sum as ⟨t, ht, et⟩
      exact ⟨ht, by rw [et, mul_comm]; rfl⟩
  rintro ⟨zk1, t⟩ ⟨rfl, ht⟩
  refine rounds_loop_spec proof tp h _ ?_ n hn p9 p8 d8 d9 hp9 hp8' hd8 hd9 t o ht ho
  unfold zkOf lcR
  rcases hz : proof.zk with _ | z <;> rcases hc : tp.libra_challenge with _ | c <;>
    rw [hz, hc] at hzk <;> first | rfl | cases hzk

/-! ### The whole function -/

/-- `zrs` copies the array. -/
theorem zrs_spec {N : Usize} (v : Array U4 N) :
    reference_sumcheck.zrs v ⦃ a => ∀ k < N.val, a.val[k]! = v.val[k]! ⦄ := by
  unfold reference_sumcheck.zrs reference_sumcheck.zrs_loop
  step with Rel.zr_zero_array as ⟨a0⟩
  apply loop.spec_decr_nat (measure := fun s => N.val - s.2.val)
    (inv := fun s => s.2.val ≤ N.val ∧ ∀ k < s.2.val, s.1.val[k]! = v.val[k]!)
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold reference_sumcheck.zrs_loop.body
    dsimp only at hi ha ⊢
    split
    · have hiN : i.val < N.val := by scalar_tac
      step as ⟨x, hx⟩
      have hx := idx' v i.val x (by scalar_tac) hx
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [ha1]
      by_cases e : k = i.val
      · subst e; rw [aset_eq _ _ _ hiN, hx]
      · rw [aset_ne _ _ _ _ e]; exact ha k (by omega)
    · have : i.val = N.val := by scalar_tac
      simp only [spec_ok]
      rwa [this] at ha
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- The row-disabling product. -/
theorem rdp_spec (n : Usize) (hn : n.val ≤ 25) (u : Array U4 25#usize)
    (hu : ∀ i < 25, u256 (u.val[i]!) < r) (one : U4) (h1 : RV one 1) :
    reference_sumcheck.verify_sumcheck_loop u n one one 2#usize ⦃ z =>
      RV z (rdp (Ur u) n.val) ⦄ := by
  unfold reference_sumcheck.verify_sumcheck_loop
  apply loop.spec_decr_nat (measure := fun s => n.val + 2 - s.2.val)
    (inv := fun s => 2 ≤ s.2.val ∧ (s.2.val ≤ n.val ∨ s.2.val = 2) ∧
      RV s.1 (rdp (Ur u) s.2.val))
  · rintro ⟨e, i⟩ ⟨hi2, hin, he⟩
    unfold reference_sumcheck.verify_sumcheck_loop.body
    dsimp only at hi2 hin he ⊢
    split
    · have hi25 : i.val < 25 := by scalar_tac
      step as ⟨uu, euu⟩
      have euu := idx' u i.val uu (by scalar_tac) euu
      step with Rel.sub_rv one uu 1 (Ur u i.val) h1 (euu ▸ ⟨hu i.val hi25, rfl⟩) as ⟨d, hd⟩
      step with Rel.mul_rv e d _ _ he hd as ⟨e2, he2⟩
      step as ⟨i1, hi1⟩
      exact ⟨by scalar_tac, Or.inl (by scalar_tac), by rw [hi1, rdp_succ _ _ hi2]; exact he2,
        by scalar_tac⟩
    · simp only [spec_ok]
      rcases hin with h | h
      · have : i.val = n.val := by scalar_tac
        rwa [this] at he
      · have : n.val ≤ 2 := by scalar_tac
        rw [h] at he
        unfold rdp at he ⊢
        rw [Finset.Ico_eq_empty (by omega)] at he ⊢
        exact he
  · exact ⟨by simp, Or.inr (by simp), by unfold rdp; simpa using h1⟩

/-- develop's relation parameters of `tp` in the field. -/
def paramsR (rp : reference_transcript.RelationParameters) : Rel.Params :=
  ⟨(u256 rp.eta : F), (u256 rp.rom_logup_gamma : F), (u256 rp.beta : F), (u256 rp.gamma : F),
    (u256 rp.public_inputs_delta : F)⟩

/-- develop's relation sum at pow `x`. -/
def SR (proof : reference_transcript.Proof) (tp : reference_transcript.Transcript) (x : F) : F :=
  Rel.devSum (fa proof.sumcheck_evaluations) (paramsR tp.rel_params) (fa tp.alphas) x

/-- develop accepts: `log_n` in range, every round passes, and the adjusted relation sum at the
pow evaluation is the last round target. -/
def AcceptsR (proof : reference_transcript.Proof) (tp : reference_transcript.Transcript)
    (n : ℕ) : Prop :=
  ¬(n = 0 ∨ 25 < n) ∧ ∃ t x, MR proof tp n = some (t, x) ∧
    grandO (Ur tp.sumcheck_u_challenges) n (SR proof tp x) (leR proof) (lcR tp) = t

/-- What `verify_sumcheck` returns when it accepts exactly under `A`. -/
def Verdict (A : Prop) (res : core.result.Result Unit reference_error.VerifyError) : Prop :=
  (res = .Ok () ↔ A) ∧ ∀ e, res = .Err e → e = .SumcheckFailed

theorem Verdict.err {A : Prop} (h : ¬A) : Verdict A (.Err .SumcheckFailed) :=
  ⟨⟨(fun e => by cases e), fun a => absurd a h⟩, fun e he => by cases he; rfl⟩

/-- The final comparison of `verify_sumcheck`. -/
theorem final_spec {A : Prop} (x y : U4) (a b : F) (hx : RV x a) (hy : RV y b)
    (h : A ↔ a = b) :
    (do
      let c ← reference.same x y
      if c then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err reference_error.VerifyError.SumcheckFailed))
      ⦃ res => Verdict A res ⦄ := by
  step with same_F x y hx.1 hy.1 as ⟨c, hc⟩
  rw [hx.2, hy.2] at hc
  split
  · rename_i hct
    simp only [spec_ok]
    exact ⟨⟨fun _ => h.mpr (hc.mp hct), fun _ => rfl⟩, fun e he => by cases he⟩
  · rename_i hcf
    simp only [spec_ok]
    exact Verdict.err fun a => hcf (hc.mpr (h.mp a))

/-- The relation sum that `verify_sumcheck` computes. -/
theorem relation_sum_spec (proof : reference_transcript.Proof)
    (tp : reference_transcript.Transcript) (h : RefIns proof tp) (p : U4) (x : F)
    (hp : RV p x) (a : Array U4 41#usize) (a1 : Array U4 30#usize)
    (ha : ∀ k < 41, a.val[k]! = proof.sumcheck_evaluations.val[k]!)
    (ha1 : ∀ k < 30, a1.val[k]! = tp.alphas.val[k]!) :
    reference_relations.accumulate_relation_evaluations a
      { eta := tp.rel_params.eta, rom_logup_gamma := tp.rel_params.rom_logup_gamma,
        beta := tp.rel_params.beta, gamma := tp.rel_params.gamma,
        public_inputs_delta := tp.rel_params.public_inputs_delta } a1 p
      ⦃ z => RV z (SR proof tp x) ⦄ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h.rp
  exact Rel.ref_spec _ _ _ _ _ (paramsR tp.rel_params) _ _
    (fun k hk => by rw [ha k hk]; exact ⟨h.e k hk, rfl⟩)
    ⟨⟨h0, rfl⟩, ⟨h1, rfl⟩, ⟨h2, rfl⟩, ⟨h3, rfl⟩, ⟨h4, rfl⟩⟩
    (fun k hk => by rw [ha1 k hk]; exact ⟨h.al k hk, rfl⟩) hp

/-- develop's `verify_sumcheck` accepts exactly under `AcceptsR`, and rejects only with
`SumcheckFailed`. -/
theorem ref_verify_spec (proof : reference_transcript.Proof)
    (tp : reference_transcript.Transcript) (vk : reference_shplemini.VerificationKey)
    (h : RefIns proof tp) :
    reference_sumcheck.verify_sumcheck proof tp vk ⦃ res =>
      Verdict (AcceptsR proof tp vk.log_circuit_size.val) res ⦄ := by
  unfold reference_sumcheck.verify_sumcheck
  split
  · rename_i h0
    simp only [spec_ok]
    exact Verdict.err fun a => a.1 (Or.inl (by rw [h0]; rfl))
  rename_i h0
  step as ⟨c, hc⟩
  have hc25 : c.val = 25 := by
    rw [hc]; simp only [reference_sumcheck.CONST_PROOF_SIZE_LOG_N]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp)
  split
  · rename_i hh
    simp only [spec_ok]
    exact Verdict.err fun a => a.1 (Or.inr (by scalar_tac))
  rename_i hh
  step as ⟨n, hn⟩
  have hle : vk.log_circuit_size.val ≤ 25 := by scalar_tac
  have hnv : n.val = vk.log_circuit_size.val := by
    rw [hn]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have hrange : ¬(n.val = 0 ∨ 25 < n.val) := by scalar_tac
  rw [← hnv] at hle ⊢
  have hR := verify_rounds_spec proof tp h n hle
  have hzk := h.zk
  have hnone : MR proof tp n.val = none → ¬ AcceptsR proof tp n.val := by
    rintro hm ⟨-, t, x, hm', -⟩; rw [hm] at hm'; cases hm'
  have hacc : ∀ b, MR proof tp n.val = some b → (AcceptsR proof tp n.val ↔
      grandO (Ur tp.sumcheck_u_challenges) n.val (SR proof tp b.2) (leR proof) (lcR tp) =
        b.1) := by
    intro b hm
    constructor
    · rintro ⟨-, t, x, hm', hg⟩; rw [hm] at hm'; cases hm'; exact hg
    · intro hg; exact ⟨hrange, b.1, b.2, hm, hg⟩
  unfold zkOf at hR
  rcases hz : proof.zk with _ | z <;> rcases hl : tp.libra_challenge with _ | c <;>
    rw [hz, hl] at hzk hR <;> cases hzk
  · simp only at hR ⊢
    step with one_RV as ⟨o, _⟩
    apply spec_bind hR
    rintro (⟨t, p⟩ | e) hres
    · obtain ⟨b, hm, ht, hp⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      step with zrs_spec as ⟨a, ha⟩
      step with zrs_spec as ⟨a1, ha1⟩
      step with relation_sum_spec proof tp h p _ hp a a1 ha ha1 as ⟨s, hs⟩
      refine final_spec s t _ _ hs ht ((hacc b hm).trans ?_)
      simp only [lcR, hl, grandO, Option.map_none]
    · obtain ⟨rfl, hm⟩ := hres
      apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) _)
      rintro cf rfl
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact (spec_ok _).mpr (Verdict.err (hnone hm))
  · simp only at hR ⊢
    step with one_RV as ⟨o, ho⟩
    apply spec_bind hR
    rintro (⟨t, p⟩ | e) hres
    · obtain ⟨b, hm, ht, hp⟩ := hres
      simp only [core.result.Result.Insts.CoreOpsTry.branch]
      step with zrs_spec as ⟨a, ha⟩
      step with zrs_spec as ⟨a1, ha1⟩
      step with relation_sum_spec proof tp h p _ hp a a1 ha ha1 as ⟨s, hs⟩
      step with rdp_spec n hle tp.sumcheck_u_challenges h.u o ho as ⟨ev, hev⟩
      step with Rel.sub_rv o ev _ _ ho hev as ⟨d, hd⟩
      step with Rel.mul_rv s d _ _ hs hd as ⟨f1, hf1⟩
      step with BatchInverse.mul_RV z.libra_evaluation c _ _ rfl rfl as ⟨f2, hf2⟩
      step with Rel.add_rv f1 f2 _ _ hf1 hf2 as ⟨gr, hgr⟩
      refine final_spec gr t _ _ hgr ht ((hacc b hm).trans ?_)
      simp only [lcR, leR, hz, hl, grandO, Option.map_some]
    · obtain ⟨rfl, hm⟩ := hres
      apply spec_bind (core.result.Result.Insts.CoreOpsTry.branch_Err.spec (T := _) _)
      rintro cf rfl
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
      exact (spec_ok _).mpr (Verdict.err (hnone hm))

end Sumcheck.Stage
