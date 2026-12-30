import FieldProof.PublicInputsCheck
import FieldProof.PublicInputsCore
import FieldProof.ClaimsShplemini
import FieldProof.TranscriptStage
/-! The public-input delta stage: the core's `compute_public_input_delta` over a `HostLog`, which
reads the inputs 32 words at a time and requests one inverse hint, against develop's, which takes
the list of words and inverts exactly. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace PublicInputs

open Claims (U4)
open Sumcheck (F fv)
open Sumcheck.Round (A9)
open Rel.Core (FV)
open Parser (numAt)
open Tx (seg RV SameFr)
open Shplemini.Core (hint Hinted fr_inverse_v fzero_v)
open Shplemini (wordsOf GoodHints)

/-- The model values of the words of the bytes `pi`. -/
def pw (pi : List U8) (k : ℕ) : F := (numAt pi k : F)

/-- `run` over `a + b` inputs is `run` over the first `a`, then over the next `b`. -/
theorem run_add (B : F) (xs : ℕ → F) (a b : ℕ) (s : St) :
    run B xs (a + b) s = run B (fun k => xs (a + k)) b (run B xs a s) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [run]; rw [ih]

/-- `absorb_words` takes one model step for each whole word. -/
theorem absorb_words_v (d : ultrahonk_core.public_inputs.PublicInputDelta) (B : F) (s : St)
    (hd : CRep d B s) (data : Slice U8) :
    ultrahonk_core.public_inputs.absorb_words d data ⦃ d' =>
      CRep d' B (run B (pw data.val) (data.length / 32) s) ⦄ := by
  unfold ultrahonk_core.public_inputs.absorb_words ultrahonk_core.public_inputs.absorb_words_loop
  apply loop.spec_decr_nat (measure := fun st => data.length / 32 - st.2.val)
    (inv := fun st => st.2.val ≤ data.length / 32 ∧ CRep st.1 B (run B (pw data.val) st.2.val s))
  · rintro ⟨d, i⟩ ⟨hi, hd⟩
    unfold ultrahonk_core.public_inputs.absorb_words_loop.body
    dsimp only at hi hd ⊢
    simp only [Parser.fes]
    step as ⟨n, hn⟩
    split
    · have hil : i.val < data.length / 32 := by scalar_tac
      step as ⟨a, ha⟩
      step as ⟨e, he⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨w, hw, hwl⟩
      have hlen : w.len = 32#usize := by
        apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; scalar_tac
      rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hlen]
      simp only [bind_ok, core.result.Result.unwrap]
      step with from_array_v as ⟨f, hf⟩
      rw [Parser.beNum_of_seg data.val i.val _ (by
        rw [Array.from_val, hw, he, ha]
        simp only [Tx.seg, List.slice]
        congr 1 <;> [omega; (congr 1; omega)]) (by
        have : data.val.length = data.length := rfl
        omega)] at hf
      step with absorb_v d _ _ hd f _ hf as ⟨d1, hd1⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj]; exact hd1
    · have : i.val = data.length / 32 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hd; exact hd
  · exact ⟨by simp, hd⟩

/-- The chunk loop takes one model step for each word of the public inputs. -/
theorem chunks_v (log : host_log.HostLog) (d : ultrahonk_core.public_inputs.PublicInputDelta)
    (B : F) (s : St) (hd : CRep d B s) (h32 : log.public_inputs.length % 32 = 0)
    (buf : Array U8 1024#usize) :
    ultrahonk_core.public_inputs.compute_public_input_delta_loop0 LP log d
      (Slice.len log.public_inputs) buf 0#usize ⦃ d' =>
      CRep d' B (run B (pw log.public_inputs.val) (log.public_inputs.length / 32) s) ⦄ := by
  unfold ultrahonk_core.public_inputs.compute_public_input_delta_loop0
  have hpl : log.public_inputs.val.length = log.public_inputs.length := rfl
  apply loop.spec_decr_nat (measure := fun st => log.public_inputs.length - st.2.2.val)
    (inv := fun st => st.2.2.val ≤ log.public_inputs.length ∧ st.2.2.val % 32 = 0 ∧
      CRep st.1 B (run B (pw log.public_inputs.val) (st.2.2.val / 32) s))
  · rintro ⟨d, buf, start⟩ ⟨hs, hs32, hd⟩
    unfold ultrahonk_core.public_inputs.compute_public_input_delta_loop0.body
    dsimp only at hs hs32 hd ⊢
    split
    swap
    · have : start.val = log.public_inputs.length := by scalar_tac
      simp only [spec_ok]
      rw [this] at hd; exact hd
    rename_i hlt
    step as ⟨left, hleft⟩
    apply spec_bind (Pₘ := fun (c : Usize) => 0 < c.val ∧ c.val ≤ 1024 ∧ c.val % 32 = 0 ∧
      start.val + c.val ≤ log.public_inputs.length)
    · simp only [ultrahonk_core.public_inputs.BYTES_PER_READ]
      split <;> simp only [spec_ok] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
    rintro count ⟨c1, c2, c3, c4⟩
    step as ⟨t, back, hsv, _, hback'⟩
    have hsl : t.length = count.val := by scalar_tac
    step with read_spec log start t (by rw [hsl]; exact c4) as ⟨s1, hs1⟩
    rw [hsl] at hs1
    have hs1l : s1.val.length = count.val := by
      rw [hs1]; simp; omega
    step as ⟨s2, hs2⟩
    have hs2v : s2.val = s1.val := by
      have hbl : buf.val.length = 1024 := by simp
      rw [hs2, Array.val_to_slice, hback', Tx.setSlice_eq _ _ _ (by omega)]
      simp only [List.slice, List.take_zero, List.nil_append, List.drop_zero, Nat.sub_zero]
      rw [← hs1l, List.take_left']
      rfl
    have hs2l : s2.length = count.val := by
      show s2.val.length = _; rw [hs2v, hs1l]
    step with absorb_words_v d B _ hd s2 as ⟨d1, hd1⟩
    step as ⟨start1, hst⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [show start1.val / 32 = start.val / 32 + count.val / 32 by omega, run_add]
    rw [hs2l] at hd1
    convert hd1 using 1
    apply run_congr
    intro k hk
    unfold pw
    rw [numAt_part log.public_inputs.val _ (start.val / 32) count.val k (by rw [hs2v, hs1]; congr 2; omega) (by rw [hs2v, hs1l]; omega)]
  · exact ⟨by simp, by simp, by simpa [run] using hd⟩

/-- The limb loop takes one model step for each of the eight limbs. -/
theorem limbs_v (d : ultrahonk_core.public_inputs.PublicInputDelta) (B : F) (s : St)
    (hd : CRep d B s) (lim : Array A9 8#usize) (hl : ∀ k < 8, Valid (lim.val[k]!)) :
    ultrahonk_core.public_inputs.compute_public_input_delta_loop1 lim d 0#usize ⦃ d' =>
      CRep d' B (run B (frv lim) 8 s) ⦄ := by
  unfold ultrahonk_core.public_inputs.compute_public_input_delta_loop1
  apply loop.spec_decr_nat (measure := fun st => 8 - st.2.val)
    (inv := fun st => st.2.val ≤ 8 ∧ CRep st.1 B (run B (frv lim) st.2.val s))
  · rintro ⟨q, j⟩ ⟨hj, hq⟩
    unfold ultrahonk_core.public_inputs.compute_public_input_delta_loop1.body
    dsimp only at hj hq ⊢
    simp only [ultrahonk_core.types.PAIRING_POINTS_SIZE]
    split
    · have hj8 : j.val < 8 := by scalar_tac
      step as ⟨x, hx⟩
      have hxv : x = lim.val[j.val]! := by rw [hx, getElem!_pos]
      step with absorb_v q _ _ hq x _ ⟨hxv ▸ hl j.val hj8, rfl⟩ as ⟨q1, hq1⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hj1]
      simp only [run]
      convert hq1 using 2
      rw [frv, hxv]
    · have : j.val = 8 := by scalar_tac
      simp only [spec_ok]
      rw [this] at hq; exact hq
  · exact ⟨by simp, hd⟩

/-- The host instance of `HostLog`. -/
abbrev HI := host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64

/-- What the core's delta does after the products `S`: on a zero denominator it returns `None` and
requests nothing; otherwise it requests the inverse of the denominator and returns `coreDelta` of
the answer. -/
def Finish (log : host_log.HostLog) (S : St) (o : Option A9) (log' : host_log.HostLog) : Prop :=
  if S.den = 0 then o = none ∧ log' = log else
    Hinted log S.den log' ∧
    match o with
    | none => coreDelta S.num S.den (hint log) = none
    | some c => Valid c ∧ coreDelta S.num S.den (hint log) = some (fv c)

/-- The end of the core's delta, from the products `S`. -/
theorem finish_stage (log : host_log.HostLog) (hh : log.hints.val.length < Usize.max)
    (d : ultrahonk_core.public_inputs.PublicInputDelta) (B : F) (S : St) (hd : CRep d B S) :
    (do
      let f ← ultrahonk_core.public_inputs.PublicInputDelta.impl.denominator d
      let b ← ultrahonk_core.field.Fr.is_zero f
      if b then ok (none, log)
      else do
        let (h, log1) ← HI.fr_inverse log f
        let o ← ultrahonk_core.public_inputs.PublicInputDelta.finish d h
        ok (o, log1)) ⦃ o log' => Finish log S o log' ⦄ := by
  simp only [ultrahonk_core.public_inputs.PublicInputDelta.impl.denominator, bind_ok]
  step with fzero_v _ _ hd.2.2.1 as ⟨z, hz⟩
  unfold Finish
  split
  · rename_i h
    simp only [spec_ok, uncurry'_pair]
    rw [ite_eq_left (hz.mp h)]
    exact ⟨trivial, trivial⟩
  · rename_i h
    step with fr_inverse_v log hh _ _ hd.2.2.1 (fun e => h (hz.mpr e)) as ⟨y, log1, hy, hlog⟩
    step with finish_v d B _ hd y _ hy as ⟨o, ho⟩
    rw [ite_eq_right (fun e => h (hz.mpr e))]
    exact ⟨hlog, ho⟩

/-- The core's delta from any log. -/
theorem core_delta_stage (log : host_log.HostLog) (h32 : log.public_inputs.length % 32 = 0)
    (hh : log.hints.val.length < Usize.max) (lim : Array A9 8#usize) (b g : A9) (B G : F)
    (off : U64) (hl : ∀ k < 8, Valid (lim.val[k]!)) (hb : FV b B) (hg : FV g G) :
    ultrahonk_core.public_inputs.compute_public_input_delta HI LP log lim b g off ⦃ o log' =>
      Finish log (model B G off.val (pw log.public_inputs.val) (log.public_inputs.length / 32)
        (frv lim)) o log' ⦄ := by
  unfold ultrahonk_core.public_inputs.compute_public_input_delta
  apply spec_bind (new_v b g B G hb hg off)
  intro d hd
  simp only [host_log.HostLog.Insts.Ultrahonk_corePublic_inputsPublicInputs.byte_len, bind_ok]
  apply spec_bind (chunks_v log d B _ hd h32 _)
  intro d1 hd1
  apply spec_bind (limbs_v d1 B _ hd1 lim hl)
  intro d2 hd2
  unfold model
  exact finish_stage log hh d2 B _ hd2

/-- `word_at` copies the 32 bytes from `start`. -/
theorem word_at_spec (pi : Slice U8) (start : Usize) (o : ℕ) (hs : start.val = 32 * o)
    (hl : 32 * (o + 1) ≤ pi.length) :
    reference_verify.word_at pi start ⦃ w => w.val = seg pi.val o 1 ⦄ := by
  unfold reference_verify.word_at reference_verify.word_at_loop
  have hpl : pi.length = pi.val.length := rfl
  apply loop.spec_decr_nat (measure := fun st => 32 - st.2.val)
    (inv := fun st => st.2.val ≤ 32 ∧ ∀ k < st.2.val, st.1.val[k]! = pi.val[32 * o + k]!)
  · rintro ⟨w, i⟩ ⟨hi, hw⟩
    unfold reference_verify.word_at_loop.body
    dsimp only at hi hw ⊢
    simp only [reference_transcript.FIELD_ELEMENT_SIZE]
    split
    · have hi32 : i.val < 32 := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨x, hx⟩
      step as ⟨w1, hw1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, ?_, by omega⟩
      intro k hk
      rw [hw1]
      by_cases hki : k = i.val
      · subst hki
        rw [Tx.get_set_eq _ _ _ (by simpa using hi32), hx, getElem!_pos _ _ (by scalar_tac)]
        congr 1; omega
      · rw [Tx.get_set_ne _ _ _ _ hki]
        exact hw k (by omega)
    · have : i.val = 32 := by scalar_tac
      simp only [spec_ok]
      apply List.ext_getElem (by rw [Tx.seg_length _ _ _ (by omega)]; simp)
      intro k hk1 hk2
      have hk : k < 32 := by simpa using hk1
      rw [← getElem!_pos, ← getElem!_pos, hw k (by omega), Tx.seg_get _ _ _ _ (by omega) (by omega)]
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- `whole_words` returns the whole words of `pi` in order. -/
theorem whole_words_spec (pi : Slice U8) :
    reference_verify.whole_words pi ⦃ v => v.val.length = pi.length / 32 ∧
      ∀ k < pi.length / 32, (v.val[k]!).val = seg pi.val k 1 ⦄ := by
  unfold reference_verify.whole_words reference_verify.whole_words_loop
  simp only [reference_transcript.FIELD_ELEMENT_SIZE]
  step as ⟨n, hn⟩
  have hn : n.val = pi.length / 32 := by simpa using hn
  apply loop.spec_decr_nat (measure := fun st => n.val - st.2.val)
    (inv := fun st => st.2.val ≤ n.val ∧ st.1.val.length = st.2.val ∧
      ∀ k < st.2.val, (st.1.val[k]!).val = seg pi.val k 1)
  · rintro ⟨v, i⟩ ⟨hi, hvl, hv⟩
    unfold reference_verify.whole_words_loop.body
    dsimp only at hi hvl hv ⊢
    simp only [reference_transcript.FIELD_ELEMENT_SIZE]
    split
    · have hin : i.val < n.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step with word_at_spec pi i1 i.val (by omega) (by omega) as ⟨w, hw⟩
      step with alloc.vec.Vec.push_spec v w (by scalar_tac) as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by rw [hv1]; simp; omega, ?_, by omega⟩
      intro k hk
      rw [hv1]
      by_cases hki : k = i.val
      · subst hki
        have : (v.val ++ [w])[i.val]! = w := by
          rw [← hvl, getElem!_pos (v.val ++ [w]) v.val.length (by simp)]; simp
        rw [this]; exact hw
      · have : k < v.val.length := by omega
        have h1 := hv k (by omega)
        rw [getElem!_pos v.val k this] at h1
        rw [getElem!_pos (v.val ++ [w]) k (by simp; omega), List.getElem_append_left this]
        exact h1
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok]
      rw [this, hn] at hvl hv
      exact ⟨hvl, hv⟩
  · exact ⟨by simp, by simp, fun k hk => by simp at hk⟩

/-- The words of `whole_words` have the model values of the bytes. -/
theorem words_eq (pi : Slice U8) (v : alloc.vec.Vec (Array U8 32#usize))
    (hv : ∀ k < pi.length / 32, (v.val[k]!).val = seg pi.val k 1) :
    ∀ k < pi.length / 32, words (alloc.vec.Vec.deref v) k = pw pi.val k := by
  intro k hk
  have hpl : pi.length = pi.val.length := rfl
  unfold words pw
  simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [Parser.beNum_of_seg pi.val k _ (hv k hk) (by omega)]

/-- The delta stage. From two logs `l1` and `l2` that differ at most in hints, on public inputs
that are whole words and on equal limbs, β and γ: develop's side takes no log; the core makes no
host call, and appends the hints `H`, which is empty or the denominator. When every hint of `H`
got a correct answer, both sides return the same delta, or the core returns `None` and develop
`InvertOfZero`. Otherwise the core returns `None`. -/
theorem delta_stage (l1 l2 : host_log.HostLog) (hl : Tx.SameLog l1 l2)
    (h32 : l1.public_inputs.length % 32 = 0) (hh : l1.hints.val.length < Usize.max)
    (lim : Array A9 8#usize) (lim' : Array U4 8#usize)
    (hlim : ∀ k < 8, SameFr (lim.val[k]!) (lim'.val[k]!)) (b g : A9) (b' g' : U4)
    (hb : SameFr b b') (hg : SameFr g g') (off : U64) (v : alloc.vec.Vec (Array U8 32#usize))
    (hv : reference_verify.whole_words l1.public_inputs = ok v) :
    ultrahonk_core.public_inputs.compute_public_input_delta HI LP l1 lim b g off ⦃ d o1 =>
      reference_public_inputs.compute_public_input_delta (alloc.vec.Vec.deref v) lim' b' g' off
        ⦃ d' =>
        ∃ H, H.length ≤ 1 ∧ o1 = { l1 with hints := o1.hints } ∧ o1.hints.val = l1.hints.val ++ H ∧
          Tx.SameLog o1 l2 ∧
          (GoodHints l1.answers l1.hints.val.length H →
            match d, d' with
            | some x, .Ok y => SameFr x y
            | none, .Err e => e = .InvertOfZero
            | _, _ => False) ∧
          (¬ GoodHints l1.answers l1.hints.val.length H → d = none) ⦄ ⦄ := by
  have hws := whole_words_spec l1.public_inputs
  rw [hv] at hws
  obtain ⟨hvl, hvw⟩ := (spec_ok _).mp hws
  have hvl' : (alloc.vec.Vec.deref v).length = l1.public_inputs.length / 32 := by
    rw [← hvl]; simp [alloc.vec.Vec.deref, Slice.length, Slice.from_val]
  obtain ⟨B, hbB, hbR⟩ := hb
  obtain ⟨G, hgG, hgR⟩ := hg
  have hL := fun k hk => (Tx.sameFr_iff _ _).mp (hlim k hk)
  apply spec_mono (core_delta_stage l1 h32 hh lim b g B G off (fun k hk => (hL k hk).1) hbB hgG)
  rintro ⟨d, o1⟩ hA
  apply spec_mono (ref_delta_spec (alloc.vec.Vec.deref v) lim' b' g' off (fun k hk => (hL k hk).2.1)
    hbR.1 hgR.1)
  intro d' hB
  have hm : model (u256 b') (u256 g') off.val (words (alloc.vec.Vec.deref v))
      (alloc.vec.Vec.deref v).length (nums lim')
      = model B G off.val (pw l1.public_inputs.val) (l1.public_inputs.length / 32) (frv lim) := by
    unfold model
    rw [hbR.2, hgR.2, hvl', run_congr _ _ _ _ _ (words_eq l1.public_inputs v hvw),
      run_congr _ (nums lim') (frv lim) 8 _ fun k hk => (hL k hk).2.2.symm]
  rw [hm] at hB
  dsimp only [uncurry'_pair] at hA hB
  unfold Finish at hA
  revert hA hB
  generalize model B G off.val (pw l1.public_inputs.val) (l1.public_inputs.length / 32)
    (frv lim) = s
  intro hA hB
  split at hA
  · rename_i h0
    obtain ⟨rfl, rfl⟩ := hA
    refine ⟨[], by simp, rfl, by simp, hl, fun _ => ?_, fun h => absurd (Shplemini.good_nil _ _) h⟩
    cases d' with
    | Ok y => exact absurd hB.2 (by simp [refDelta, h0])
    | Err e => exact hB.1
  · rename_i h0
    obtain ⟨⟨e1, e2⟩, ho⟩ := hA
    refine ⟨_, by simp, e1, e2, ?_, fun hgd => ?_, fun hbd => ?_⟩
    · unfold Tx.SameLog at hl ⊢; rw [e1]; exact hl
    · have hi := (Shplemini.good_one l1 _).mp hgd
      cases d' with
      | Err e => exact absurd hB.2 (by simp [refDelta, h0])
      | Ok y =>
        have hr : refDelta s.num s.den = some (s.num * hint l1) := by
          rw [refDelta, ite_eq_right h0, Sumcheck.pow_r_sub_two, eq_inv_of_mul_eq_one_right hi]
        have hy : (u256 y : F) = s.num * hint l1 := by
          have := hB.2; rw [hr] at this; exact (Option.some.inj this).symm
        cases d with
        | none => exact absurd ho (by simp [coreDelta, hi])
        | some x =>
          refine (Tx.sameFr_iff x y).mpr ⟨ho.1, hB.1, ?_⟩
          have := ho.2
          rw [coreDelta, ite_eq_left hi] at this
          rw [hy]; exact (Option.some.inj this).symm
    · have hi : ¬ s.den * hint l1 = 1 := fun h => hbd ((Shplemini.good_one l1 _).mpr h)
      cases d with
      | none => rfl
      | some x => exact absurd ho.2 (by simp [coreDelta, hi])

end PublicInputs
