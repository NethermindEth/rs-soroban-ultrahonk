import FieldProof.ShpleminiCore
import FieldProof.ShpleminiRefMain
/-! The Shplemini stage: the core and develop make the same host calls and return the same result,
for every input and host answer. The core's inverse hint is checked, so a wrong one rejects. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Sumcheck (F)
open Core (Rep coreErr HI hint StagePost)

/-- Two logs that differ at most in the inverse hints, which only the core requests. -/
def SameLog (a b : HL) : Prop := b = { a with hints := b.hints }

/-- The verifier error of the same name. -/
def refErr : ultrahonk_core.CheckError → reference_error.VerifyError
  | .SumcheckFailed => .SumcheckFailed
  | .GeminiChallengeInSubgroup => .GeminiChallengeInSubgroup
  | .ConsistencyCheckFailed => .ConsistencyCheckFailed
  | .ShpleminiFailed => .ShpleminiFailed

/-- The model rejects a `log_n` outside `1..=25` and a zero denominator. -/
theorem run_bad (s : Scalars) (p : Points)
    (h : s.n = 0 ∨ 25 < s.n ∨ ∃ i < batchSize s, den s i = 0) :
    run s p = .error .ShpleminiFailed := by
  unfold run claim
  by_cases h1 : s.n = 0 ∨ 25 < s.n
  · rw [ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_left (by tauto)]; rfl

/-- The model's errors keep their names in the core. -/
theorem run_err (s : Scalars) (p : Points) (e : reference_error.VerifyError)
    (h : run s p = .error e) : refErr (coreErr e) = e := by
  unfold run claim at h
  split_ifs at h
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h <;> rfl
  · cases h

/-- The number that four little-endian words hold. -/
def wordsVal (w : Array U64 4#usize) : ℕ :=
  w.val[0]!.val + w.val[1]!.val * 2 ^ 64 + w.val[2]!.val * 2 ^ 128 + w.val[3]!.val * 2 ^ 192

theorem wordsVal_of (x : F) : wordsVal (wordsOf x) = x.val := by
  have hx : x.val < 2 ^ 256 := (ZMod.val_lt x).trans Library.r_lt
  have h : ∀ k, (w64 x.val k).val = x.val / 2 ^ (64 * k) % 2 ^ 64 := fun k => by unfold w64; rfl
  have e : wordsVal (wordsOf x) = (w64 x.val 0).val + (w64 x.val 1).val * 2 ^ 64 +
      (w64 x.val 2).val * 2 ^ 128 + (w64 x.val 3).val * 2 ^ 192 := by
    simp [wordsVal, wordsOf, Array.make]
  rw [e, h, h, h, h]
  norm_num at hx ⊢
  omega

/-- The hints `H`, requested after `m` others, all got a correct answer: each times its answer,
read modulo `r`, is 1. -/
def GoodHints (answers : host_log.Answers) (m : ℕ) (H : List (Array U64 4#usize)) : Prop :=
  ∀ (k : ℕ) (w : Array U64 4#usize), H[k]? = some w →
    (wordsVal w : F) * (Consistency.Core.beNum
      (answers.inverses.val.getD (m + k) (Array.repeat 32#usize 0#u8)) : F) = 1

theorem good_nil (a : host_log.Answers) (m : ℕ) : GoodHints a m [] := by
  intro k w h; simp at h

theorem good_one (log : HL) (x : F) :
    GoodHints log.answers log.hints.val.length [wordsOf x] ↔ x * hint log = 1 := by
  have e : (wordsVal (wordsOf x) : F) = x := by rw [wordsVal_of, ZMod.natCast_zmod_val]
  constructor
  · intro h
    have := h 0 _ rfl
    rwa [e] at this
  · intro h k w hw
    cases k with
    | zero => cases hw; rw [e]; exact h
    | succ k => simp at hw

/-- The core's `P0` or error is develop's, and the core's negated `kzg` is develop's `P1`. -/
def SameResult (kzg : Point) (a : core.result.Result Point ultrahonk_core.CheckError)
    (b : core.result.Result (Point × Point) reference_error.VerifyError) : Prop :=
  match a with
  | .Ok p0 => ∃ p1, b = .Ok (p0, p1) ∧ ∀ h : HL, ultrahonk_core.verify.negate HI h kzg = ok p1
  | .Err e => b = .Err (refErr e)

/-- The Shplemini stage, from any two logs that differ at most in hints. `H` are the core's
hints. If they are correct, both sides append the same calls `C`, use the same number of answers
and return the same result. If not, the core rejects and makes no call. -/
def Joined (kzg : Point) (l1 l2 : HL) (a : core.result.Result Point ultrahonk_core.CheckError)
    (ours : HL) (b : core.result.Result (Point × Point) reference_error.VerifyError)
    (theirs : HL) : Prop :=
  ∃ H, ours.hints.val = l1.hints.val ++ H ∧ theirs.hints = l2.hints ∧
    (GoodHints l1.answers l1.hints.val.length H →
      (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
      SameLog ours theirs ∧ SameResult kzg a b) ∧
    (¬ GoodHints l1.answers l1.hints.val.length H →
      a = .Err .ShpleminiFailed ∧ ours = { l1 with hints := ours.hints })

theorem joined_of (s : Scalars) (p : Points) (l1 l2 : HL) (hl : SameLog l1 l2)
    (a : core.result.Result Point ultrahonk_core.CheckError) (ours : HL)
    (b : core.result.Result (Point × Point) reference_error.VerifyError) (theirs : HL)
    (hA : StagePost s p l1 a ours) (hB : RefPost s p l2 b theirs) :
    Joined p.kzg l1 l2 a ours b theirs := by
  have hth : theirs.hints = l2.hints := by
    unfold RefPost at hB
    split at hB
    · rw [hB.2]
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := hB; rw [h]
  have herr : ∀ e, run s p = .error e → a = .Err (coreErr e) →
      ours = { l1 with hints := ours.hints } →
      (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
        SameLog ours theirs ∧ SameResult p.kzg a b := by
    intro e hr ha ho
    unfold RefPost at hB
    rw [hr] at hB
    obtain ⟨hb, ht⟩ := hB
    refine ⟨⟨[], by rw [ho]; simp, by rw [ht]; simp⟩, ?_, ?_⟩
    · unfold SameLog at hl ⊢
      rw [ht, ho]; exact hl
    · rw [ha, hb]; show _ = _; rw [run_err s p e hr]
  unfold StagePost at hA
  split at hA
  · rename_i hbad
    obtain ⟨ha, ho⟩ := hA
    refine ⟨[], by rw [ho]; simp, hth, fun _ => herr _ (run_bad s p hbad) ha (by rw [ho]),
      fun h => absurd (good_nil _ _) h⟩
  · obtain ⟨hints, hh, hA⟩ := hA
    split at hA
    · rename_i hne
      obtain ⟨ha, ho⟩ := hA
      refine ⟨_, by rw [ho]; exact hh, hth, fun h => absurd ((good_one _ _).mp h) hne,
        fun _ => ⟨ha, by rw [ho]⟩⟩
    · rename_i heq
      have hgood := (good_one l1 _).mpr (not_not.mp heq)
      rcases hr : run s p with e | ts
      · rw [hr] at hA
        obtain ⟨ha, ho⟩ := hA
        exact ⟨_, by rw [ho]; exact hh, hth, fun _ => herr e hr ha (by rw [ho]),
          fun h => absurd hgood h⟩
      · rw [hr] at hA
        obtain ⟨ps, ss, calls, used, g1, g2, g3, g4, ha, ho⟩ := hA
        unfold RefPost at hB
        rw [hr] at hB
        obtain ⟨ps', ss', calls', used', q, k1, k2, k3, k4, hq, hb, ht⟩ := hB
        have eps : ps = ps' := alloc.vec.Vec.ext _ _ (g1.trans k1.symm)
        have ess : ss = ss' := alloc.vec.Vec.ext _ _ (g2.trans k2.symm)
        subst eps ess
        unfold SameLog at hl
        have hlc : l2.calls = l1.calls := by rw [hl]
        have hlu : l2.points_used = l1.points_used := by rw [hl]
        have hla : l2.answers = l1.answers := by rw [hl]
        have ec : calls' = calls := alloc.vec.Vec.ext _ _ (by rw [k3, g3, hlc])
        have eu : used' = used := UScalar.eq_of_val_eq (by rw [k4, g4, hlu])
        refine ⟨_, by rw [ho]; exact hh, hth, fun _ => ⟨⟨_, by rw [ho]; exact g3,
          by rw [ht]; exact k3⟩, ?_, ?_⟩, fun h => absurd hgood h⟩
        · unfold SameLog
          rw [ht, ho, ec, eu, hl]
        · rw [ha]
          refine ⟨q, by rw [hb, hla, hlu], fun h => ?_⟩
          obtain ⟨q', h1, h2⟩ := Negate.negate_eq HI h p.kzg p.kzg rfl
          rw [hq, ok.injEq] at h1; subst h1
          exact h2

/-- `ours` keeps the rejected points, the public inputs and the answers of `l`. -/
def Frame (l ours : HL) : Prop :=
  ours.bad = l.bad ∧ ours.public_inputs = l.public_inputs ∧ ours.answers = l.answers

/-- The stage adds at most one call, one hint and one point answer, and no other. -/
def GrowsByOne (l ours : HL) : Prop :=
  ours.calls.val.length ≤ l.calls.val.length + 1 ∧
    ours.hints.val.length ≤ l.hints.val.length + 1 ∧
    ours.points_used.val ≤ l.points_used.val + 1 ∧ ours.digests_used = l.digests_used ∧
    ours.pairings_used = l.pairings_used

theorem grows_of (s : Scalars) (p : Points) (l : HL)
    (a : core.result.Result Point ultrahonk_core.CheckError) (ours : HL)
    (h : StagePost s p l a ours) : Frame l ours ∧ GrowsByOne l ours := by
  unfold StagePost at h
  unfold Frame GrowsByOne
  split at h
  · rw [h.2]; simp
  · obtain ⟨hints, hh, h⟩ := h
    have hl : hints.val.length = l.hints.val.length + 1 := by rw [hh]; simp
    split at h
    · rw [h.2]; simp [hl]
    · split at h
      · rw [h.2]; simp [hl]
      · obtain ⟨ps, ss, calls, used, -, -, h3, h4, -, h⟩ := h
        have hc : calls.val.length = l.calls.val.length + 1 := by rw [h3]; simp
        rw [h]; simp [hl, hc, h4]

/-- The generator that the core's `verify` passes to this stage. -/
theorem generator_bytes_eq : ultrahonk_core.verify.generator_bytes = ok genPoint := by
  unfold ultrahonk_core.verify.generator_bytes
  dsimp only
  rw [Core.update_ok _ _ _ (by simp)]
  simp only [bind_ok]
  rw [Core.update_ok _ _ _ (by simp)]
  rfl

/-- The Shplemini stage: the core's `verify_shplemini` against develop's, on inputs that hold the
same model values, from any two logs that differ at most in hints, with room for one more call,
hint and point answer. -/
theorem shplemini_stage (s : Scalars) (p : Points)
    (pf : ultrahonk_core.proof.Proof host_log.Bytes64) (vk : Array Point 28#usize)
    (tp : ultrahonk_core.types.Transcript) (hr : Rep s p pf vk tp) (lcs : U64)
    (hs : s.n = lcs.val) (pf' : reference_transcript.Proof)
    (vk' : reference_shplemini.VerificationKey) (tp' : reference_transcript.Transcript)
    (hr' : RepRef s p pf' vk' tp') (l1 l2 : HL) (hl : SameLog l1 l2)
    (hc : l1.calls.val.length < Usize.max) (hh : l1.hints.val.length < Usize.max)
    (hu : l1.points_used.val < Usize.max) :
    ultrahonk_core.shplemini.verify_shplemini HI l1 pf lcs vk tp genPoint ⦃ a ours =>
      reference_shplemini.verify_shplemini l2 pf' vk' tp' ⦃ b theirs =>
        Joined pf.kzg_quotient l1 l2 a ours b theirs ∧ Frame l1 ours ∧
          GrowsByOne l1 ours ⦄ ⦄ := by
  have hc2 : l2.calls.val.length < Usize.max := by
    unfold SameLog at hl; rw [hl]; exact hc
  have hu2 : l2.points_used.val < Usize.max := by
    unfold SameLog at hl; rw [hl]; exact hu
  apply spec_mono (Core.verify_shplemini_spec s p pf vk tp hr lcs hs l1 hc hh hu)
  rintro ⟨a, ours⟩ hA
  apply spec_mono (ref_verify_shplemini_spec s p pf' vk' tp' hr' l2 hc2 hu2)
  rintro ⟨b, theirs⟩ hB
  have := joined_of s p l1 l2 hl a ours b theirs hA hB
  rw [← hr.kzg] at this
  exact ⟨this, grows_of s p l1 a ours hA⟩

end Shplemini
