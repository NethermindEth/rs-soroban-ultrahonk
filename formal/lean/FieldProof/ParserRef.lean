import FieldProof.ParserCore
/-! Specs of the reads of the reference parser `src/reference_proof.rs`, against the model of
`ParserDefs`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)

open Claims (U4)

/-- The reference `fr` reads word `o`: its number when below `r`, otherwise
`NonCanonicalField`. -/
theorem ref_fr_spec (rd : reference_transcript.Reader) (pf : Slice U8) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 1) ≤ pf.length) :
    reference_proof.fr rd pf ⦃ res rd' =>
      rd'.pos.val = 32 * (o + 1) ∧
      match res with
      | .Ok x => numAt pf.val o < r ∧ u256 x = numAt pf.val o
      | .Err e => e = .NonCanonicalField ∧ ¬ numAt pf.val o < r ⦄ := by
  unfold reference_proof.fr
  step with ref_word_spec rd pf o hp hl as ⟨w, rd1, hw, hp1⟩
  have hn := beNum_of_seg pf.val o w hw hl
  step with Library.R_spec as ⟨m, hm⟩
  step with Tx.be_number_spec w as ⟨u, hu⟩
  step with Library.less_spec u m as ⟨b, hb⟩
  rw [hu, hm, hn] at hb
  split
  · step with Tx.decode_spec w as ⟨x, hx⟩
    have hlt : numAt pf.val o < r := hb.mp (by assumption)
    refine ⟨hp1, hlt, ?_⟩
    rw [hx, hn, Nat.mod_eq_of_lt hlt]
  · simp only [spec_ok]
    exact ⟨hp1, rfl, fun h => by simp_all⟩

/-- `from_xy x y` is `x || y`. -/
theorem from_xy_spec (x y : Array U8 32#usize) :
    reference_proof.from_xy x y ⦃ p => p.val = x.val ++ y.val ⦄ := by
  unfold reference_proof.from_xy reference_transcript.FIELD_ELEMENT_SIZE
  step*
  have hx : x.val.length = 32 := by simp
  have hy : y.val.length = 32 := by simp
  simp_all [List.setSlice!, Array.repeat]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)]

/-- `try_from_xy` with `HostLog`: `x || y` when both coordinates are below `pB` and the
point is not in `bad`. -/
theorem try_from_xy_spec (h : host_log.HostLog) (x y : Array U8 32#usize) :
    reference_proof.try_from_xy host_log.HostLog.Insts.Field_proofReference_proofCurveCheck h x y
      ⦃ res => match res with
      | .Ok p => p.val = x.val ++ y.val ∧ Good h.bad (x.val ++ y.val)
      | .Err _ => ¬ Good h.bad (x.val ++ y.val) ⦄ := by
  unfold reference_proof.try_from_xy
  simp only [good_append]
  step with fp_in_range_spec x as ⟨b, hb⟩
  split
  · step with fp_in_range_spec y as ⟨b1, hb1⟩
    split
    · step with from_xy_spec x y as ⟨p, hp⟩
      have hlt := join_lt x y p hp (hb.mp (by assumption)) (hb1.mp (by assumption))
      step with host_on_curve_spec h p hlt.1 hlt.2 as ⟨b2, hb2⟩
      rw [hp] at hb2
      split <;> simp_all
    · simp only [spec_ok]; simp_all
  · simp only [spec_ok]; simp_all

/-- The reference `g1` reads words `o` and `o + 1`: the point `x || y` when the host accepts
it, otherwise `InvalidPoint`. -/
theorem ref_g1_spec (h : host_log.HostLog) (rd : reference_transcript.Reader) (pf : Slice U8)
    (o : ℕ) (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 2) ≤ pf.length) :
    reference_proof.g1 host_log.HostLog.Insts.Field_proofReference_proofCurveCheck rd pf h
      ⦃ res rd' =>
      rd'.pos.val = 32 * (o + 2) ∧
      match res with
      | .Ok p => p.val = seg pf.val o 2 ∧ Good h.bad (seg pf.val o 2)
      | .Err e => e = .InvalidPoint ∧ ¬ Good h.bad (seg pf.val o 2) ⦄ := by
  unfold reference_proof.g1
  step with ref_word_spec rd pf o hp (by omega) as ⟨x, rd1, hx, hp1⟩
  step with ref_word_spec rd1 pf (o + 1) hp1 (by omega) as ⟨y, rd2, hy, hp2⟩
  have hs : x.val ++ y.val = seg pf.val o 2 := by rw [hx, hy, Tx.seg_append]
  step with try_from_xy_spec h x y as ⟨q, hq⟩
  rw [hs] at hq
  split <;> simp_all

/-- The reference error of the same name as a core error. -/
def ofPE : PE → reference_error.VerifyError
  | .ProofLength => .ProofLength
  | .NonCanonicalField => .NonCanonicalField
  | .LimbOutOfRange => .LimbOutOfRange
  | .InvalidPoint => .InvalidPoint
  | .PointAtInfinity => .PointAtInfinity

abbrev HR := host_log.HostLog.Insts.Field_proofReference_proofCurveCheck

/-- `g1_if` reads a point at word `o` when `zk`. -/
theorem ref_g1_if_spec (h : host_log.HostLog) (rd : reference_transcript.Reader) (pf : Slice U8)
    (zk : Bool) (o : ℕ) (hp : rd.pos.val = 32 * o) (hl : 32 * (o + 2 * z zk) ≤ pf.length) :
    reference_proof.g1_if HR rd pf h zk ⦃ res rd' =>
      match res with
      | .Ok q => firstErr h.bad pf.val (opt zk [.p]) o = none ∧
          rd'.pos.val = 32 * (o + 2 * z zk) ∧ (zk = true → q.val = seg pf.val o 2)
      | .Err e => ∃ q, e = ofPE q ∧ firstErr h.bad pf.val (opt zk [.p]) o = some q ⦄ := by
  unfold reference_proof.g1_if
  cases zk
  · simp [opt, fe_nil, hp, Tx.zb]
  · simp only [ite_true]
    apply spec_mono (ref_g1_spec h rd pf o hp (by simpa [Tx.zb] using hl))
    rintro ⟨res, rd1⟩ ⟨hp1, hres⟩
    rcases res with q | e
    · obtain ⟨hq, hg⟩ := hres
      simp [opt, fe_p, hg, hp1, hq, Tx.zb]
    · obtain ⟨he, hg⟩ := hres
      exact ⟨.InvalidPoint, he, by simp [opt, fe_p, hg]⟩

/-- `fr_if` reads a scalar at word `o` when `zk`. -/
theorem ref_fr_if_spec (bad : Slice (Array U8 64#usize)) (rd : reference_transcript.Reader)
    (pf : Slice U8) (zk : Bool) (o : ℕ) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + z zk) ≤ pf.length) :
    reference_proof.fr_if rd pf zk ⦃ res rd' =>
      match res with
      | .Ok x => firstErr bad pf.val (opt zk [.s]) o = none ∧
          rd'.pos.val = 32 * (o + z zk) ∧ (zk = true → u256 x = numAt pf.val o ∧ numAt pf.val o < r)
      | .Err e => ∃ q, e = ofPE q ∧ firstErr bad pf.val (opt zk [.s]) o = some q ⦄ := by
  unfold reference_proof.fr_if
  cases zk
  · simp only [Bool.false_eq_true, ite_false]
    step as ⟨u, hu⟩
    simp [opt, fe_nil, hp, Tx.zb]
  · simp only [ite_true]
    apply spec_mono (ref_fr_spec rd pf o hp (by simpa [Tx.zb] using hl))
    rintro ⟨res, rd1⟩ ⟨hp1, hres⟩
    rcases res with q | e
    · obtain ⟨hg, hq⟩ := hres
      simp [opt, fe_s, hg, hp1, hq, Tx.zb]
    · obtain ⟨he, hg⟩ := hres
      exact ⟨.NonCanonicalField, he, by simp [opt, fe_s, hg]⟩

theorem ref_brpl_spec (zk : Bool) :
    reference_transcript.batched_relation_partial_length zk ⦃ c => c.val = cnt zk ⦄ := by
  unfold reference_transcript.batched_relation_partial_length
    reference_transcript.ZK_BATCHED_RELATION_PARTIAL_LENGTH
    reference_transcript.BATCHED_RELATION_PARTIAL_LENGTH
  cases zk <;> simp [cnt, Tx.zb]

/-- `read_frs` reads `count` scalars from word `o` into the first entries of `out`. -/
theorem read_frs_spec {N : Usize} (rd : reference_transcript.Reader) (pf : Slice U8)
    (out : Array U4 N) (count : Usize) (o : ℕ) (hc : count.val ≤ N.val)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + count.val) ≤ pf.length) :
    reference_proof.read_frs rd pf out count ⦃ res rd' out' =>
      match res with
      | .Ok () => Canon pf.val o count.val ∧ rd'.pos.val = 32 * (o + count.val) ∧
          (∀ k < count.val, u256 (out'.val[k]!) = numAt pf.val (o + k)) ∧
          (∀ k, count.val ≤ k → out'.val[k]! = out.val[k]!)
      | .Err e => e = .NonCanonicalField ∧ ¬ Canon pf.val o count.val ⦄ := by
  unfold reference_proof.read_frs reference_proof.read_frs_loop
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader × Array U4 N × Usize) =>
      count.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ count.val ∧ st.1.pos.val = 32 * (o + st.2.2.val) ∧
      Canon pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, u256 (st.2.1.val[k]!) = numAt pf.val (o + k)) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = out.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hcan, hv, hrest⟩
    unfold reference_proof.read_frs_loop.body
    dsimp only at hi hp1 hcan hv hrest ⊢
    split
    · step with ref_fr_spec rd1 pf (o + i.val) (by rw [hp1]) (by scalar_tac) as
        ⟨res, rd2, hp2, hres⟩
      split
      · rename_i f
        obtain ⟨hlt, hf⟩ := hres
        step as ⟨out2, hout2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hcan k hki
          · rw [show k = i.val by omega]; exact hlt
        · intro k hk
          rw [hout2]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hf
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hout2, get_set_ne _ _ _ _ (by omega)]
          exact hrest k (by omega)
      · obtain ⟨he, hn⟩ := hres
        simp only [spec_ok]
        exact ⟨he, fun hc' => hn (hc' i.val (by scalar_tac))⟩
    · have : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hcan hv hrest
      exact ⟨hcan, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun k _ => rfl⟩

/-- `read_points` reads `count` points from word `o` into the first entries of `out`. -/
theorem read_points_spec {N : Usize} (h : host_log.HostLog) (rd : reference_transcript.Reader)
    (pf : Slice U8) (out : Array (Array U8 64#usize) N) (count : Usize) (o : ℕ)
    (hc : count.val ≤ N.val) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + 2 * count.val) ≤ pf.length) :
    reference_proof.read_points HR rd pf h out count ⦃ res rd' out' =>
      match res with
      | .Ok () => Pts h.bad pf.val o count.val ∧ rd'.pos.val = 32 * (o + 2 * count.val) ∧
          (∀ k < count.val, (out'.val[k]!).val = seg pf.val (o + 2 * k) 2) ∧
          (∀ k, count.val ≤ k → out'.val[k]! = out.val[k]!)
      | .Err e => e = .InvalidPoint ∧ ¬ Pts h.bad pf.val o count.val ⦄ := by
  unfold reference_proof.read_points reference_proof.read_points_loop
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader × Array (Array U8 64#usize) N × Usize) =>
      count.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ count.val ∧ st.1.pos.val = 32 * (o + 2 * st.2.2.val) ∧
      Pts h.bad pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, (st.2.1.val[k]!).val = seg pf.val (o + 2 * k) 2) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = out.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hpts, hv, hrest⟩
    unfold reference_proof.read_points_loop.body
    dsimp only at hi hp1 hpts hv hrest ⊢
    split
    · step with ref_g1_spec h rd1 pf (o + 2 * i.val) (by rw [hp1]) (by scalar_tac)
        as ⟨res, rd2, hp2, hres⟩
      split
      · rename_i q
        obtain ⟨hq, hg⟩ := hres
        step as ⟨out2, hout2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hpts k hki
          · rw [show k = i.val by omega]; exact hg
        · intro k hk
          rw [hout2]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hq
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hout2, get_set_ne _ _ _ _ (by omega)]
          exact hrest k (by omega)
      · obtain ⟨he, hn⟩ := hres
        simp only [spec_ok]
        exact ⟨he, fun hc' => hn (hc' i.val (by scalar_tac))⟩
    · have : i.val = count.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hpts hv hrest
      exact ⟨hpts, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun k _ => rfl⟩

/-- The reference `read_round` reads `(cnt zk)` scalars from word `o` into the first entries of
`row`. -/
theorem read_round_spec (rd : reference_transcript.Reader) (pf : Slice U8)
    (row : Array U4 9#usize) (zk : Bool) (o : ℕ)
    (hp : rd.pos.val = 32 * o) (hl : 32 * (o + (cnt zk)) ≤ pf.length) :
    reference_proof.read_round rd pf row zk ⦃ res rd' row' =>
      match res with
      | .Ok () => Canon pf.val o (cnt zk) ∧ rd'.pos.val = 32 * (o + (cnt zk)) ∧
          (∀ k < (cnt zk), u256 (row'.val[k]!) = numAt pf.val (o + k)) ∧
          (∀ k, (cnt zk) ≤ k → row'.val[k]! = row.val[k]!)
      | .Err e => e = .NonCanonicalField ∧ ¬ Canon pf.val o (cnt zk) ⦄ := by
  unfold reference_proof.read_round reference_proof.read_round_loop
  have hc9 : cnt zk ≤ 9 := by unfold cnt; cases zk <;> simp [Tx.zb]
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader × Array U4 9#usize
      × Usize) => (cnt zk) - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ (cnt zk) ∧ st.1.pos.val = 32 * (o + st.2.2.val) ∧
      Canon pf.val o st.2.2.val ∧
      (∀ k < st.2.2.val, u256 (st.2.1.val[k]!) = numAt pf.val (o + k)) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]! = row.val[k]!))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hcan, hv, hrest⟩
    unfold reference_proof.read_round_loop.body
    dsimp only at hi hp1 hcan hv hrest ⊢
    step with ref_brpl_spec zk as ⟨c, hc⟩
    split
    · step with ref_fr_spec rd1 pf (o + i.val) (by rw [hp1]) (by scalar_tac) as
        ⟨res, rd2, hp2, hres⟩
      split
      · rename_i f
        obtain ⟨hlt, hf⟩ := hres
        step as ⟨out2, hout2⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2]; scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
        · intro k hk
          by_cases hki : k < i.val
          · exact hcan k hki
          · rw [show k = i.val by omega]; exact hlt
        · intro k hk
          rw [hout2]
          by_cases hki : k = i.val
          · subst hki; rw [get_set_eq _ _ _ (by scalar_tac)]; exact hf
          · rw [get_set_ne _ _ _ _ (by omega)]; exact hv k (by omega)
        · intro k hk
          rw [hout2, get_set_ne _ _ _ _ (by omega)]
          exact hrest k (by omega)
      · obtain ⟨he, hn⟩ := hres
        simp only [spec_ok]
        exact ⟨he, fun hc' => hn (hc' i.val (by scalar_tac))⟩
    · have : i.val = (cnt zk) := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hcan hv hrest
      exact ⟨hcan, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], fun k hk => by simp at hk, fun k hk => by simp at hk,
      fun k _ => rfl⟩

/-- The reference `read_rounds` reads `log_n` rounds of `(cnt zk)` scalars from word `o`. -/
theorem read_rounds_spec (rd : reference_transcript.Reader) (pf : Slice U8)
    (out : Array (Array U4 9#usize) 25#usize) (n : Usize) (zk : Bool) (o : ℕ)
    (hn : n.val ≤ 25) (hp : rd.pos.val = 32 * o)
    (hl : 32 * (o + n.val * (cnt zk)) ≤ pf.length) :
    reference_proof.read_rounds rd pf out n zk ⦃ res rd' out' =>
      match res with
      | .Ok () => Canon pf.val o (n.val * (cnt zk)) ∧
          rd'.pos.val = 32 * (o + n.val * (cnt zk)) ∧
          (∀ i < n.val, ∀ k < (cnt zk), u256 (rc out' i k) = numAt pf.val (o + i * (cnt zk) + k)) ∧
          (∀ i k, n.val ≤ i ∨ (cnt zk) ≤ k → rc out' i k = rc out i k)
      | .Err e => e = .NonCanonicalField ∧ ¬ Canon pf.val o (n.val * (cnt zk)) ⦄ := by
  unfold reference_proof.read_rounds reference_proof.read_rounds_loop
  have hc9 : cnt zk ≤ 9 := by unfold cnt; cases zk <;> simp [Tx.zb]
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader ×
      Array (Array U4 9#usize) 25#usize × Usize) => n.val - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ n.val ∧ st.1.pos.val = 32 * (o + st.2.2.val * (cnt zk)) ∧
      Canon pf.val o (st.2.2.val * (cnt zk)) ∧
      (∀ i < st.2.2.val, ∀ k < (cnt zk), u256 (rc st.2.1 i k) = numAt pf.val (o + i * (cnt zk) + k)) ∧
      (∀ i k, st.2.2.val ≤ i ∨ (cnt zk) ≤ k → rc st.2.1 i k = rc out i k))
  · rintro ⟨rd1, out1, i⟩ ⟨hi, hp1, hcan, hv, hrest⟩
    unfold reference_proof.read_rounds_loop.body
    dsimp only at hi hp1 hcan hv hrest ⊢
    split
    · have hi25 : i.val < 25 := by scalar_tac
      step as ⟨row, back, hrow, hback⟩
      have hmul : i.val * (cnt zk) + (cnt zk) ≤ n.val * (cnt zk) := by
        have := Nat.mul_le_mul_right (cnt zk) (show i.val + 1 ≤ n.val by scalar_tac)
        rw [Nat.add_mul, Nat.one_mul] at this; exact this
      step with read_round_spec rd1 pf row zk (o + i.val * (cnt zk)) (by rw [hp1])
        (by omega) as ⟨res, rd2, row2, hres⟩
      split
      · obtain ⟨hcr, hp2, hvr, hrr⟩ := hres
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, by rw [hp2, hi1, Nat.add_mul, Nat.one_mul]; ring, ?_, ?_, ?_,
          by scalar_tac⟩
        · rw [hi1, Nat.add_mul, Nat.one_mul, Canon_add]; exact ⟨hcan, hcr⟩
        · intro j hj k hk
          simp only [rc]
          rw [hback]
          by_cases hji : j = i.val
          · subst hji
            rw [get_set_eq _ _ _ (by scalar_tac)]
            exact hvr k hk
          · rw [get_set_ne _ _ _ _ hji]; exact hv j (by scalar_tac) k hk
        · intro j k hjk
          simp only [rc]
          rw [hback]
          by_cases hji : j = i.val
          · subst hji
            rw [get_set_eq _ _ _ (by scalar_tac)]
            rcases hjk with h1 | h1
            · scalar_tac
            · rw [hrr k h1, hrow]
              have := hrest i.val k (Or.inr h1)
              simp only [rc] at this
              rw [← this, getElem!_pos out1.val i.val (by scalar_tac)]
          · rw [get_set_ne _ _ _ _ hji]
            exact hrest j k (by scalar_tac)
      · obtain ⟨he, hn'⟩ := hres
        simp only [spec_ok]
        refine ⟨he, fun hc' => hn' ?_⟩
        have := (Canon_add (pf := pf.val) o (i.val * (cnt zk)) (cnt zk)).mp
          (fun k hk => hc' k (by omega))
        exact this.2
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this] at hp1 hcan hv hrest
      exact ⟨hcan, hp1, hv, hrest⟩
  · exact ⟨by simp, by simp [hp], by simp [Canon], fun i hi => by simp at hi,
      fun i k _ => rfl⟩

end Parser
