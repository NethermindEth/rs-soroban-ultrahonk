import FieldProof.SumcheckLoopDefs
/-! What `ultrahonk_core::sumcheck::{verify_rounds, verify_final}` compute, in the field. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Loop

open Round

abbrev A9 := Array U32 9#usize

/-- The field values of the round univariates: entry `k` of row `i`. -/
def Yc (rows : Array (Array A9 9#usize) 25#usize) : ℕ → ℕ → F :=
  fun i k => pv ((rows.val[i]!).val[k]!)

/-- The field values of an array of challenges. -/
def Uc (c : Array A9 25#usize) : ℕ → F := fun i => fv (c.val[i]!)

/-- Every entry of every row is a kernel operand. -/
def RowsValid (rows : Array (Array A9 9#usize) 25#usize) : Prop :=
  ∀ i < 25, ∀ k < 9, Valid ((rows.val[i]!).val[k]!)

/-- Every challenge is a kernel operand. -/
def ChValid (c : Array A9 25#usize) : Prop := ∀ i < 25, Valid (c.val[i]!)

/-- The domain size of a flavour: 9 points for ZK, 8 otherwise. -/
def width (zk : Bool) : ℕ := if zk then 9 else 8

theorem width_le (zk : Bool) : width zk ≤ 9 := by unfold width; split <;> omega

/-- What the round loop returns, against the model after `n` rounds. -/
def RoundsPost (M : ℕ → Option (F × F)) (n : ℕ)
    (res : core.result.Result (A9 × A9) ultrahonk_core.CheckError) : Prop :=
  match res with
  | .Ok (t, p) => Valid t ∧ Valid p ∧ M n = some (pv t, fv p)
  | .Err e => e = .SumcheckFailed ∧ M n = none

/-- `Plain + Plain == Plain` tests the field equation. -/
theorem plain_eq_spec (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Plain.Insts.CoreCmpPartialEqPlain.eq a b ⦃ e =>
      (e = true ↔ pv a = pv b) ⦄ := by
  unfold ultrahonk_core.field.Plain.Insts.CoreCmpPartialEqPlain.eq
  apply spec_mono (eq_spec a b ha hb)
  intro e he
  rw [he, pv, pv, ZMod.natCast_eq_natCast_iff']

/-- `check_sum` tests `y[0] + y[1] = target`. -/
theorem check_sum_spec (y : Array A9 9#usize) (t : A9) (hy : ∀ k < 9, Valid (y.val[k]!))
    (ht : Valid t) :
    ultrahonk_core.sumcheck.check_sum y t ⦃ b =>
      (b = true ↔ pv (y.val[0]!) + pv (y.val[1]!) = pv t) ⦄ := by
  unfold ultrahonk_core.sumcheck.check_sum
  step as ⟨p0, e0⟩
  step as ⟨p1, e1⟩
  rw [← getElem!_pos] at e0 e1
  subst e0 e1
  step with add_p _ _ (hy 0 (by norm_num)) (hy 1 (by norm_num)) as ⟨s, hs, es⟩
  apply spec_mono (plain_eq_spec s t hs ht)
  intro b hb
  rw [hb, es]

/-- The round loop follows `roundsModel` from round `i` on. -/
theorem rounds_loop_spec (ZK : Bool) (n : Usize) (hn : n.val ≤ 25)
    (rows : Array (Array A9 9#usize) 25#usize) (u g : Array A9 25#usize)
    (hr : RowsValid rows) (hu : ChValid u) (hg : ChValid g) (t0 : F)
    (t p : A9) (i : Usize) (hi : i.val ≤ n.val) (ht : Valid t) (hp : Valid p)
    (hM : roundsModel (width ZK) (Yc rows) (Uc u) (Uc g) t0 i.val = some (pv t, fv p)) :
    ultrahonk_core.sumcheck.rounds_loop ZK n rows u g t p i ⦃ res =>
      RoundsPost (roundsModel (width ZK) (Yc rows) (Uc u) (Uc g) t0) n.val res ⦄ := by
  unfold ultrahonk_core.sumcheck.rounds_loop
  apply loop.spec_decr_nat (measure := fun s => n.val - s.2.2.val)
    (inv := fun s => s.2.2.val ≤ n.val ∧ Valid s.1 ∧ Valid s.2.1 ∧
      roundsModel (width ZK) (Yc rows) (Uc u) (Uc g) t0 s.2.2.val = some (pv s.1, fv s.2.1))
  · rintro ⟨t, p, i⟩ ⟨hi, ht, hp, hM⟩
    unfold ultrahonk_core.sumcheck.rounds_loop.body
    dsimp only at hi ht hp hM ⊢
    have hstep : roundsModel (width ZK) (Yc rows) (Uc u) (Uc g) t0 (i.val + 1) =
        roundStep (width ZK) (Yc rows i.val) (Uc u i.val) (Uc g i.val)
          (some (pv t, fv p)) := by
      rw [roundsModel, hM]
    split
    · have hi25 : i.val < 25 := by scalar_tac
      have hnone : roundsModel (width ZK) (Yc rows) (Uc u) (Uc g) t0 (i.val + 1) = none →
          roundsModel (width ZK) (Yc rows) (Uc u) (Uc g) t0 n.val = none := fun h =>
        roundsModel_none _ _ _ _ _ _ _ h (by scalar_tac)
      step as ⟨row, erow⟩
      rw [← getElem!_pos] at erow
      have hrv : ∀ k < 9, Valid (row.val[k]!) := fun k hk => erow ▸ hr i.val hi25 k hk
      step as ⟨uu, euu⟩
      rw [← getElem!_pos] at euu
      have huv : Valid uu := euu ▸ hu i.val hi25
      step with check_sum_spec row t hrv ht as ⟨b, hb⟩
      have hY : Yc rows i.val = fun k => pv (row.val[k]!) := by
        funext k; rw [Yc, erow]
      have hU : Uc u i.val = fv uu := by rw [Uc, euu]
      split
      · rename_i hbt
        have hsum : Yc rows i.val 0 + Yc rows i.val 1 = pv t := by
          rw [hY]; exact hb.mp hbt
        have hnext : ultrahonk_core.sumcheck.next_target_sum_zk row uu ⦃ res =>
            (∀ q, res = some q → Valid q) ∧ res.map pv = naiveNext 9 (Yc rows i.val) (fv uu) ⦄ ∧
          ultrahonk_core.sumcheck.next_target_sum row uu ⦃ res =>
            (∀ q, res = some q → Valid q) ∧
              res.map pv = naiveNext 8 (Yc rows i.val) (fv uu) ⦄ := by
          refine ⟨?_, ?_⟩
          · refine spec_mono (Sumcheck.core_next_target_sum_zk_spec points_spec
              minus_squares_spec inv_factorial_8_spec row uu hrv huv) ?_
            rintro res ⟨h1, h2⟩
            exact ⟨h1, by rw [h2, optNext9_eq, hY]⟩
          · refine spec_mono (Sumcheck.core_next_target_sum_spec points_spec
              pair_offsets_spec inv_factorial_7_spec row uu hrv huv) ?_
            rintro res ⟨h1, h2⟩
            exact ⟨h1, by rw [h2, optNext8_eq, hY]⟩
        apply spec_bind (Pₘ := fun res => (∀ q, res = some q → Valid q) ∧
          res.map pv = naiveNext (width ZK) (Yc rows i.val) (fv uu))
        · cases ZK
          · exact hnext.2
          · exact hnext.1
        rintro next ⟨hv, hnx⟩
        rcases next with _ | target
        · simp only [spec_ok, RoundsPost, true_and]
          refine hnone ?_
          rw [hstep, roundStep, ite_eq_left hsum, hU, ← hnx]; rfl
        · step as ⟨gg, egg⟩
          rw [← getElem!_pos] at egg
          have hgv : Valid gg := egg ▸ hg i.val hi25
          step with Sumcheck.core_pow_spec gg p uu hgv hp huv as ⟨p1, hp1, ep1⟩
          step as ⟨i1, hi1⟩
          refine ⟨by scalar_tac, hv target rfl, hp1, ?_, by scalar_tac⟩
          rw [hi1, hstep, roundStep, ite_eq_left hsum, hU, ← hnx]
          simp only [Option.map_some, ep1, Uc, egg]
      · rename_i hbt
        simp only [spec_ok, RoundsPost, true_and]
        refine hnone ?_
        rw [hstep, roundStep, ite_eq_right]
        rw [hY]; exact fun h => hbt (hb.mpr h)
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok, RoundsPost]
      rw [← this]
      exact ⟨ht, hp, hM⟩
  · exact ⟨hi, ht, hp, hM⟩

/-- The initial round target: `libra_sum * libra_challenge` for ZK, zero otherwise. -/
def t0 (ls : F) (lc : Option F) : F :=
  match lc with
  | none => 0
  | some c => ls * c

/-- What `verify_rounds` returns: rejections of `log_n` out of range, then the round loop. -/
def VerifyRoundsPost (rows : Array (Array A9 9#usize) 25#usize) (u g : Array A9 25#usize)
    (ls : F) (lc : Option F) (n : ℕ)
    (res : core.result.Result (A9 × A9) ultrahonk_core.CheckError) : Prop :=
  if n = 0 ∨ 25 < n then res = .Err .SumcheckFailed
  else RoundsPost (roundsModel (width lc.isSome) (Yc rows) (Uc u) (Uc g) (t0 ls lc)) n res

theorem plain_zero_spec : Valid ultrahonk_core.field.Plain.ZERO ∧
    pv ultrahonk_core.field.Plain.ZERO = 0 := by
  unfold ultrahonk_core.field.Plain.ZERO
  obtain ⟨h, e⟩ := valid_ZERO
  exact ⟨h, by rw [pv, e]; simp⟩

/-- `&Plain * &Fr`. -/
theorem mul_pf' (a b : A9) (ha : Valid a) (hb : Valid b) :
    Shared1Plain.Insts.CoreOpsArithMulShared0FrPlain.mul a b ⦃ c =>
      Valid c ∧ pv c = pv a * fv b ⦄ := by
  unfold Shared1Plain.Insts.CoreOpsArithMulShared0FrPlain.mul
  step with mul_lz a b (lz_of_valid ha) (fac6_of_lz (lz_of_valid hb)) as ⟨c, hc, e⟩
  exact ⟨hc, e⟩

/-- `verify_rounds` checks the range of `log_n`, then runs the round loop. -/
theorem verify_rounds_spec (n : Usize) (rows : Array (Array A9 9#usize) 25#usize)
    (u g : Array A9 25#usize) (hr : RowsValid rows) (hu : ChValid u) (hg : ChValid g)
    (ls : A9) (hls : Valid ls) (lc : Option A9) (hlc : ∀ c, lc = some c → Valid c) :
    ultrahonk_core.sumcheck.verify_rounds n rows u g ls lc ⦃ res =>
      VerifyRoundsPost rows u g (pv ls) (lc.map fv) n.val res ⦄ := by
  unfold ultrahonk_core.sumcheck.verify_rounds
  split
  · rename_i h
    simp only [spec_ok, VerifyRoundsPost]
    rw [ite_eq_left (Or.inl (by scalar_tac))]
    trivial
  split
  · rename_i h0 h
    simp only [ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N] at h
    simp only [spec_ok, VerifyRoundsPost]
    rw [ite_eq_left (Or.inr (by scalar_tac))]
    trivial
  rename_i h0 h
  simp only [ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N] at h
  have hn : ¬(n.val = 0 ∨ 25 < n.val) := by scalar_tac
  have hn25 : n.val ≤ 25 := by scalar_tac
  simp only [VerifyRoundsPost, ite_eq_right hn]
  rcases lc with _ | c
  · simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]
    apply spec_bind (Pₘ := fun x => x = ultrahonk_core.field.Plain.ZERO) ((spec_ok _).mpr rfl)
    rintro _ rfl
    obtain ⟨hz, ez⟩ := plain_zero_spec
    refine spec_mono (rounds_loop_spec false n hn25 rows u g hr hu hg 0 _ _ 0#usize
      (by simp) hz one_spec.1 ?_) ?_
    · simp [roundsModel, ez, one_spec.2]
    · intro res h; simpa [t0, width] using h
  · have hc := hlc c rfl
    step with mul_pf' ls c hls hc as ⟨t, ht, et⟩
    simp only [Option.isSome_some, ↓reduceIte]
    refine spec_mono (rounds_loop_spec true n hn25 rows u g hr hu hg (pv ls * fv c) _ _
      0#usize (by simp) ht one_spec.1 ?_) ?_
    · simp [roundsModel, et, one_spec.2]
    · intro res h; simpa [t0, width] using h

/-- `row_disabling_product` computes `rdp`. -/
theorem rdp_spec (u : Array A9 25#usize) (hu : ChValid u) (n : Usize) (hn : n.val ≤ 25) :
    ultrahonk_core.sumcheck.row_disabling_product u n ⦃ z =>
      Valid z ∧ fv z = rdp (Uc u) n.val ⦄ := by
  unfold ultrahonk_core.sumcheck.row_disabling_product
    ultrahonk_core.sumcheck.row_disabling_product_loop
  obtain ⟨h1, e1⟩ := one_spec
  apply loop.spec_decr_nat (measure := fun s => n.val + 2 - s.2.val)
    (inv := fun s => 2 ≤ s.2.val ∧ (s.2.val ≤ n.val ∨ s.2.val = 2) ∧ Valid s.1 ∧
      fv s.1 = rdp (Uc u) s.2.val)
  · rintro ⟨e, i⟩ ⟨hi2, hin, he, hev⟩
    unfold ultrahonk_core.sumcheck.row_disabling_product_loop.body
    dsimp only at hi2 hin he hev ⊢
    split
    · have hi25 : i.val < 25 := by scalar_tac
      step as ⟨uu, euu⟩
      rw [← getElem!_pos] at euu
      have huv : Valid uu := euu ▸ hu i.val hi25
      step with sub_f _ uu h1 huv as ⟨d, hd, ed⟩
      step with mul_ff' e d he hd as ⟨e2, he2, ee2⟩
      step as ⟨i1, hi1⟩
      refine ⟨by scalar_tac, Or.inl (by scalar_tac), he2, ?_, by scalar_tac⟩
      rw [hi1, rdp_succ _ _ hi2, ee2, ed, hev, e1, Uc, euu]
    · simp only [spec_ok]
      refine ⟨he, ?_⟩
      rw [hev]
      rcases hin with h | h
      · have : i.val = n.val := by scalar_tac
        rw [this]
      · have : n.val ≤ 2 := by scalar_tac
        rw [h]
        unfold rdp
        rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]
  · refine ⟨by simp, Or.inr (by simp), h1, ?_⟩
    rw [e1]; unfold rdp; simp

/-- `Fr + &Fr`. -/
theorem add_f' (a b : A9) (ha : Valid a) (hb : Valid b) :
    ultrahonk_core.field.Fr.Insts.CoreOpsArithAddShared0FrFr.add a b ⦃ c =>
      Valid c ∧ fv c = fv a + fv b ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreOpsArithAddShared0FrFr.add
  step with _root_.add_spec a b ha hb as ⟨c, hc, e⟩
  refine ⟨hc, ?_⟩
  have e' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
  push_cast at e'
  unfold fv; rw [e']; ring

/-- `to_plain` keeps the field element. -/
theorem to_plain_spec (a : A9) (ha : Valid a) :
    ultrahonk_core.field.Fr.to_plain a ⦃ c => Valid c ∧ pv c = fv a ⦄ := by
  unfold ultrahonk_core.field.Fr.to_plain
  step with Products.from_mont_spec a ha as ⟨c, hc, hlt, e⟩
  refine ⟨⟨hc, by omega⟩, ?_⟩
  unfold pv fv
  have e' := (Claims.modEq_iff_cast _ _).mp e
  push_cast at e'
  exact (eq_mul_inv_iff_mul_eq₀ rm_ne).mpr (by unfold Rm; exact e')

/-- The relation sum after the Libra adjustment. -/
def grandO (U : ℕ → F) (n : ℕ) (s e : F) (lc : Option F) : F :=
  match lc with
  | none => s
  | some c => s * (1 - rdp U n) + e * c

/-- `verify_final` accepts exactly when the adjusted relation sum is the round target. -/
theorem verify_final_spec (n : Usize) (hn : n.val ≤ 25) (u : Array A9 25#usize)
    (hu : ChValid u) (t s le : A9) (ht : Valid t) (hs : Valid s) (hle : Valid le)
    (lc : Option A9) (hlc : ∀ c, lc = some c → Valid c) :
    ultrahonk_core.sumcheck.verify_final n u t s le lc ⦃ res =>
      match res with
      | .Ok _ => grandO (Uc u) n.val (fv s) (fv le) (lc.map fv) = pv t
      | .Err e => e = .SumcheckFailed ∧
          grandO (Uc u) n.val (fv s) (fv le) (lc.map fv) ≠ pv t ⦄ := by
  unfold ultrahonk_core.sumcheck.verify_final
  apply spec_bind (Pₘ := fun g => Valid g ∧
    fv g = grandO (Uc u) n.val (fv s) (fv le) (lc.map fv))
  · rcases lc with _ | c
    · exact (spec_ok _).mpr ⟨hs, rfl⟩
    · have hc := hlc c rfl
      obtain ⟨h1, e1⟩ := one_spec
      simp only
      step with rdp_spec u hu n hn as ⟨ev, hev, eev⟩
      step with sub_f _ ev h1 hev as ⟨d, hd, ed⟩
      step with mul_ff' s d hs hd as ⟨f1, hf1, ef1⟩
      step with mul_ff le c hle hc as ⟨f2, hf2, ef2⟩
      apply spec_mono (add_f' f1 f2 hf1 hf2)
      rintro z ⟨hz, ez⟩
      refine ⟨hz, ?_⟩
      rw [ez, ef1, ef2, ed, e1, eev]; rfl
  rintro g ⟨hg, eg⟩
  step with to_plain_spec g hg as ⟨q, hq, eq⟩
  step with plain_eq_spec q t hq ht as ⟨b, hb⟩
  split
  · rename_i h
    simp only [spec_ok]
    rw [← eg, ← eq]; exact hb.mp h
  · rename_i h
    simp only [spec_ok, true_and]
    rw [← eg, ← eq]; exact fun e => h (hb.mpr e)

end Sumcheck.Loop
