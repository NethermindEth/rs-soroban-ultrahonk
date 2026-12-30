import FieldProof.ShpleminiRef
import FieldProof.ShpleminiCoreMsm
/-! The filter of zero scalars and the MSM call of `src/reference_shplemini.rs`, on a `HostLog`:
the log gains one `G1Msm` call with the kept terms, and the result is the next point answer. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Claims (U4)
open Sumcheck (F)
open Core (kept kept_succ kept_len kept_msm w64_val)

/-- `to_words` copies the limbs. -/
theorem to_words_limbs (x : U4) : crypto_bigint.uint.Uint.to_words x ⦃ w =>
    ∀ k < 4, w.val[k]! = x.limbs.val[k]! ⦄ := by
  unfold crypto_bigint.uint.Uint.to_words crypto_bigint.uint.Uint.to_words_loop
  apply loop.spec_decr_nat (measure := fun s => 4 - s.2.val)
    (inv := fun s => s.2.val ≤ 4 ∧ ∀ k < s.2.val, s.1.val[k]! = x.limbs.val[k]!)
  · rintro ⟨a, i⟩ ⟨hi, ha⟩
    unfold crypto_bigint.uint.Uint.to_words_loop.body
    dsimp only at hi ha ⊢
    split
    · have hlt : i.val < 4 := by scalar_tac
      step as ⟨l, hl⟩
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, fun k hk => ?_, by omega⟩
      rw [ha1]
      by_cases e : k = i.val
      · subst e
        rw [aset_eq _ _ _ (by simp; omega)]
        exact idx' x.limbs i.val l (by simp; omega) hl
      · rw [aset_ne _ _ _ _ e]; exact ha k (by omega)
    · have : i.val = 4 := by scalar_tac
      simp only [spec_ok]
      rw [this] at ha; exact ha
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- The host words of a scalar below `r` are those of its field element. -/
theorem words_RV (x : U4) (v : F) (hx : RV x v) :
    host_log.words x ⦃ w => w = wordsOf v ⦄ := by
  unfold host_log.words
  apply spec_mono (to_words_limbs x)
  intro w hw
  have hv : u256 x = v.val := by
    rw [← hx.2, ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
  obtain ⟨w0, w1, w2, w3, hl⟩ := List.length_eq_four.mp (show w.val.length = 4 by simp)
  have e : w0.val + w1.val * 2^64 + w2.val * 2^128 + w3.val * 2^192 = v.val := by
    rw [← hv, Library.words_of_u256]
    simp only [Library.W]
    rw [← hw 0 (by omega), ← hw 1 (by omega), ← hw 2 (by omega), ← hw 3 (by omega), hl]
    simp
  have b0 : w0.val < 2^64 := by scalar_tac
  have b1 : w1.val < 2^64 := by scalar_tac
  have b2 : w2.val < 2^64 := by scalar_tac
  have b3 : w3.val < 2^64 := by scalar_tac
  have c0 : w0 = w64 v.val 0 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c1 : w1 = w64 v.val 1 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c2 : w2 = w64 v.val 2 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  have c3 : w3 = w64 v.val 3 := UScalar.eq_of_val_eq (by rw [w64_val]; omega)
  apply Std.Array.ext
  rw [hl, c0, c1, c2, c3]; rfl

/-- `ps` and `ss` are exactly the points and scalars of `L`. -/
def Lists (L : List (Point × F)) (ps : List Point) (ss : List U4) : Prop :=
  ps = L.map (·.1) ∧ ss.length = L.length ∧
    ∀ (k : ℕ) (t : Point × F), L[k]? = some t → RV (ss[k]!) t.2

theorem Lists.snoc {L : List (Point × F)} {ps : List Point} {ss : List U4} (h : Lists L ps ss)
    (q : Point) (x : U4) (v : F) (hx : RV x v) : Lists (L ++ [(q, v)]) (ps ++ [q]) (ss ++ [x]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [h1]; simp, by simp [h2], fun k t ht => ?_⟩
  rw [List.getElem?_append] at ht
  split at ht
  · rename_i hk
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega),
      ← getElem!_pos ss k (by omega)]
    exact h3 k t ht
  · rename_i hk
    have hk : k = L.length := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at ht; cases ht
    subst hk
    simp at ht
    subst ht
    rw [getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
    simpa [h2] using hx

/-- The filter loop keeps the terms with a non-zero scalar. -/
theorem filter_spec (s : Scalars) (p : Points) (c : Array Point 67#usize) (sc : Array U4 67#usize)
    (n : Usize) (hn : n.val ≤ 67) (hS : SDone s sc n.val) (hC : CDone s p c n.val) :
    reference_shplemini.g1_msm_loop c sc n (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize
      ⦃ vp vs => Lists (kept s p n.val) vp.val vs.val ⦄ := by
  unfold reference_shplemini.g1_msm_loop
  have hmax : 67 < Usize.max := by scalar_tac
  apply loop.spec_decr_nat (measure := fun x => n.val - x.2.2.val)
    (inv := fun x => x.2.2.val ≤ n.val ∧ Lists (kept s p x.2.2.val) x.1.val x.2.1.val)
  · rintro ⟨vp, vs, i⟩ ⟨hi, hL⟩
    unfold reference_shplemini.g1_msm_loop.body
    dsimp only at hi hL ⊢
    have hkl := kept_len s p i.val
    have hlp : vp.val.length = (kept s p i.val).length := by rw [hL.1]; simp
    have hls := hL.2.1
    split
    · have hlt : i.val < n.val := by scalar_tac
      step as ⟨x, hxe⟩
      have hx := hS i.val hlt
      rw [← idx' _ i.val x (by scalar_tac) hxe] at hx
      step with is_zero_RV x _ hx as ⟨b, hb⟩
      apply spec_bind (Pₘ := fun (y : alloc.vec.Vec Point × alloc.vec.Vec U4) =>
        Lists (kept s p (i.val + 1)) y.1.val y.2.val)
      · rw [kept_succ]
        split
        · rename_i h
          rw [ite_eq_left (hb.mp h), List.append_nil]
          exact (spec_ok _).mpr hL
        · rename_i h
          rw [ite_eq_right (fun e => h (hb.mpr e))]
          step as ⟨q, hqe⟩
          have hq := hC i.val hlt
          rw [← idx' _ i.val q (by scalar_tac) hqe] at hq
          step with alloc.vec.Vec.push_spec vp q (by omega) as ⟨vp1, hvp1⟩
          step with alloc.vec.Vec.push_spec vs x (by omega) as ⟨vs1, hvs1⟩
          rw [hvp1, hvs1, ← hq]
          exact hL.snoc q x _ hx
      · rintro ⟨vp1, vs1⟩ h1
        dsimp only at h1
        simp only [uncurry_apply_pair]
        step as ⟨i1, hi1⟩
        exact ⟨by omega, by rw [hi1]; exact h1, by omega⟩
    · have : i.val = n.val := by scalar_tac
      apply (spec_ok _).mpr
      rw [this] at hL; exact hL
  · refine ⟨by simp, ?_⟩
    refine ⟨by simp [kept], by simp [kept], fun k t ht => ?_⟩
    simp [kept] at ht

/-- `msm_u256` logs the points and the scalars' words, and gives the next point answer. -/
theorem msm_u256_spec (log : host_log.HostLog) (hc : log.calls.val.length < Usize.max)
    (hu : log.points_used.val < Usize.max) (L : List (Point × F)) (hL : L.length ≤ 67)
    (P : Slice Point) (T : Slice U4) (h : Lists L P.val T.val) :
    host_log.HostLog.msm_u256 log P T ⦃ q log' => ∃ ps ss calls used, ps.val = L.map (·.1) ∧
      ss.val = L.map (fun t => wordsOf t.2) ∧
      calls.val = log.calls.val ++ [host_log.Call.G1Msm ps ss] ∧
      used.val = log.points_used.val + 1 ∧
      q = log.answers.points.val.getD log.points_used.val zeroPoint ∧
      log' = { log with calls := calls, points_used := used } ⦄ := by
  obtain ⟨hP, hS, hT⟩ := h
  have hPl : P.val.length = L.length := by rw [hP]; simp
  unfold host_log.HostLog.msm_u256
  have hmax : 67 < Usize.max := by scalar_tac
  apply spec_bind (Pₘ := fun (x : alloc.vec.Vec (Array U8 64#usize) ×
      alloc.vec.Vec (Array U64 4#usize)) =>
    x.1.val = L.map (·.1) ∧ x.2.val = L.map (fun t => wordsOf t.2))
  · unfold host_log.HostLog.msm_u256_loop
    apply loop.spec_decr_nat (measure := fun x => L.length - x.2.2.val)
      (inv := fun x => x.2.2.val ≤ L.length ∧ x.1.val = (L.take x.2.2.val).map (·.1) ∧
        x.2.1.val = (L.take x.2.2.val).map (fun t => wordsOf t.2))
    · rintro ⟨ps, ss, i⟩ ⟨hi, h1, h2⟩
      unfold host_log.HostLog.msm_u256_loop.body
      dsimp only at hi h1 h2 ⊢
      split
      · rename_i hlt
        have hlt : i.val < L.length := by rw [← hPl]; simpa using hlt
        have g2 := hT i.val L[i.val] (List.getElem?_eq_getElem hlt)
        have l1 : ps.val.length = i.val := by rw [h1]; simp; omega
        have l2 : ss.val.length = i.val := by rw [h2]; simp; omega
        step as ⟨b, hb⟩
        step with alloc.vec.Vec.push_spec ps b (by omega) as ⟨ps1, hps1⟩
        step as ⟨x, hx⟩
        have hb' : b = L[i.val].1 := by
          rw [hb]; simp [hP]
        have hx' : RV x L[i.val].2 := by
          rw [hx, ← getElem!_pos T.val i.val (by omega)]; exact g2
        step with words_RV x _ hx' as ⟨a, ha⟩
        step with alloc.vec.Vec.push_spec ss a (by omega) as ⟨ss1, hss1⟩
        step as ⟨i2, hi2⟩
        have ht : L.take i2.val = L.take i.val ++ [L[i.val]] := by
          rw [hi2, List.take_succ_eq_append_getElem hlt]
        refine ⟨by omega, ?_, ?_, by omega⟩
        · rw [hps1, h1, ht, List.map_append, hb']; rfl
        · rw [hss1, h2, ht, List.map_append, ha]; rfl
      · rename_i hge
        have : i.val = L.length := by
          have : ¬ i.val < P.val.length := by simpa using hge
          omega
        rw [this, List.take_length] at h1 h2
        exact (spec_ok _).mpr ⟨h1, h2⟩
    · exact ⟨by simp, by simp, by simp⟩
  rintro ⟨ps, ss⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold host_log.HostLog.msm_vec host_log.HostLog.next_point
  step with alloc.vec.Vec.push_spec log.calls (host_log.Call.G1Msm ps ss) hc as ⟨v, hv⟩
  step as ⟨u, hu'⟩
  split
  · rename_i hlt
    have hlt : log.points_used.val < log.answers.points.val.length := by simpa using hlt
    step as ⟨a, ha⟩
    exact ⟨ps, ss, v, u, h1, h2, hv, hu', by rw [ha, List.getD_eq_getElem _ _ hlt], rfl⟩
  · rename_i hge
    have hge : log.answers.points.val.length ≤ log.points_used.val := by simpa using hge
    apply (spec_ok _).mpr
    exact ⟨ps, ss, v, u, h1, h2, hv, hu', by rw [List.getD_eq_default _ _ hge]; rfl, rfl⟩

/-- `g1_msm` of the filled slots makes the one MSM call with the kept terms. -/
theorem g1_msm_spec (s : Scalars) (p : Points) (log : host_log.HostLog)
    (hc : log.calls.val.length < Usize.max) (hu : log.points_used.val < Usize.max)
    (c : Array Point 67#usize) (sc : Array U4 67#usize) (n : Usize) (hm : n.val = msmSize s)
    (hn : n.val ≤ 67) (hS : SDone s sc n.val) (hC : CDone s p c n.val) :
    reference_shplemini.g1_msm log c sc n ⦃ q log' => ∃ ps ss calls used,
      ps.val = (msmTerms s p).map (·.1) ∧
      ss.val = (msmTerms s p).map (fun t => wordsOf t.2) ∧
      calls.val = log.calls.val ++ [host_log.Call.G1Msm ps ss] ∧
      used.val = log.points_used.val + 1 ∧
      q = log.answers.points.val.getD log.points_used.val zeroPoint ∧
      log' = { log with calls := calls, points_used := used } ⦄ := by
  unfold reference_shplemini.g1_msm
  apply spec_bind (filter_spec s p c sc n hn hS hC)
  rintro ⟨vp, vs⟩ hL
  have hL : Lists (msmTerms s p) vp.val vs.val := by
    rw [← kept_msm, ← hm]; exact hL
  have hlen : (msmTerms s p).length ≤ 67 := by
    rw [← kept_msm, ← hm]; exact (kept_len s p n.val).trans hn
  have hne : vp.val ≠ [] := by
    rw [hL.1]; simpa using msmTerms_ne_nil s p
  simp only [uncurry_apply_pair]
  have he : alloc.vec.Vec.is_empty vp = ok false := by
    unfold alloc.vec.Vec.is_empty
    simp [hne]
  rw [he]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  exact msm_u256_spec log hc hu _ hlen _ _ (by
    unfold alloc.vec.Vec.deref
    simpa only [Slice.from_val] using hL)

end Shplemini
