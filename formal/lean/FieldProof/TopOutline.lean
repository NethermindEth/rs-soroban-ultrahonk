import FieldProof.Extraction.Funs
/-! Outline of the end-to-end theorem: the core's `verify` against develop's, from the logs that
the two key loads leave.

Each stage lemma is a field of `Stages`, in the shape the composition needs: from two logs that
differ at most in hints (`SameLog`), the core and develop append the same calls, the core alone
appends hints, and the outputs are related. `verify_part` joins them, and `TopCheck.lean` proves
the claim `check_verify` from it. The relations between stage outputs (`KeyRel`, `ProofRel`, ...)
are fields too: each stands for the model facts that the real stage lemmas state. -/
open Aeneas Aeneas.Std Result field_proof WP

set_option linter.unusedSimpArgs false

namespace TopOutline

abbrev HL := host_log.HostLog
abbrev Pt := Array U8 64#usize
abbrev W4 := Array U64 4#usize
abbrev Fr := ultrahonk_core.field.Fr
abbrev U4 := crypto_bigint.uint.Uint 4#usize
abbrev CK := ultrahonk_core.vk.VerificationKey host_log.Bytes64
abbrev RV := reference_vk.Verifier

/-- The `HostLog` instances of the core traits. -/
abbrev HI := host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64
abbrev KI := host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak
abbrev PI := host_log.HostLog.Insts.Ultrahonk_corePublic_inputsPublicInputs
abbrev CI := host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64
abbrev CC := host_log.HostLog.Insts.Field_proofReference_proofCurveCheck

/-- Two logs that differ at most in the inverse hints, which only the core requests. -/
def SameLog (a b : HL) : Prop := b = { a with hints := b.hints }

theorem SameLog.refl (a : HL) : SameLog a a := rfl

/-- Every counter and list of `l` is at most `n` long: room for the calls of the later stages. -/
def Small (l : HL) (n : ℕ) : Prop :=
  l.calls.val.length ≤ n ∧ l.hints.val.length ≤ n ∧ l.digests_used.val ≤ n ∧
    l.points_used.val ≤ n ∧ l.pairings_used.val ≤ n

/-! ### Hints -/

/-- The scalar field modulus. -/
def r : ℕ := 21888242871839275222246405745257275088548364400416034343698204186575808495617

/-- The number of 32 big-endian bytes. -/
def beNum (b : Array U8 32#usize) : ℕ := b.val.foldl (fun acc x => acc * 256 + x.val) 0

/-- The number that four little-endian words hold. -/
def wordsVal (w : W4) : ℕ :=
  w.val[0]!.val + w.val[1]!.val * 2 ^ 64 + w.val[2]!.val * 2 ^ 128 + w.val[3]!.val * 2 ^ 192

/-- The hints `H`, requested after `m` others, all got a correct answer: each times its answer,
read modulo `r`, is 1 modulo `r`. -/
def GoodHints (answers : host_log.Answers) (m : ℕ) (H : List W4) : Prop :=
  ∀ (k : ℕ) (w : W4), H[k]? = some w →
    wordsVal w * beNum (answers.inverses.val.getD (m + k) (Array.repeat 32#usize 0#u8)) % r = 1

theorem good_nil (a : host_log.Answers) (m : ℕ) : GoodHints a m [] := by
  intro k w h; simp at h

theorem good_append (a : host_log.Answers) (m : ℕ) (H1 H2 : List W4) :
    GoodHints a m (H1 ++ H2) ↔ GoodHints a m H1 ∧ GoodHints a (m + H1.length) H2 := by
  constructor
  · intro h
    refine ⟨fun k w hk => ?_, fun k w hk => ?_⟩
    · have hl : k < H1.length := (List.getElem?_eq_some_iff.mp hk).1
      exact h k w (by rw [List.getElem?_append_left hl]; exact hk)
    · have := h (H1.length + k) w (by
        rw [List.getElem?_append_right (by omega)]; simpa using hk)
      rwa [← Nat.add_assoc] at this
  · rintro ⟨h1, h2⟩ k w hk
    by_cases hl : k < H1.length
    · exact h1 k w (by rw [List.getElem?_append_left hl] at hk; exact hk)
    · rw [List.getElem?_append_right (by omega)] at hk
      have := h2 (k - H1.length) w hk
      rwa [show m + H1.length + (k - H1.length) = m + k by omega] at this

/-! ### Outcomes and error names -/

/-- The end-to-end outcome: accepted, the key rejected, or the proof rejected. -/
inductive Out where
  | accept
  | key (e : reference_vk.VkLoadError)
  | err (e : reference_error.VerifyError)

/-- The develop key error of the same name. -/
def vkName : ultrahonk_core.vk.VkError → reference_vk.VkLoadError
  | .InvalidLength => .InvalidLength
  | .InvalidParameters => .InvalidParameters
  | .InvalidPoint => .InvalidPoint

/-- The develop verifier error of the same name. -/
def errName : ultrahonk_core.verify.VerifyError → reference_error.VerifyError
  | .ProofLength => .ProofLength
  | .PublicInputsLength => .PublicInputsLength
  | .NonCanonicalField => .NonCanonicalField
  | .LimbOutOfRange => .LimbOutOfRange
  | .InvalidPoint => .InvalidPoint
  | .PointAtInfinity => .PointAtInfinity
  | .InvertOfZero => .InvertOfZero
  | .SumcheckFailed => .SumcheckFailed
  | .GeminiChallengeInSubgroup => .GeminiChallengeInSubgroup
  | .ConsistencyCheckFailed => .ConsistencyCheckFailed
  | .ShpleminiFailed => .ShpleminiFailed

/-- The outcome of a develop verifier result. -/
def refOut : core.result.Result Unit reference_error.VerifyError → Out
  | .Ok () => .accept
  | .Err e => .err e

/-- The outcome of a core verifier result. -/
def coreOut : core.result.Result Unit ultrahonk_core.verify.VerifyError → Out
  | .Ok () => .accept
  | .Err e => .err (errName e)


/-! ### Log shapes -/

/-- `l'` keeps the rejected points, the public inputs and the answers of `l`. -/
def Frame (l l' : HL) : Prop :=
  l'.bad = l.bad ∧ l'.public_inputs = l.public_inputs ∧ l'.answers = l.answers

/-! ### The two sides -/

/-- The core's `verify` over the recording host. -/
abbrev coreVerify := @ultrahonk_core.verify.verify HL _ _ HI KI PI

/-- Develop's `UltraHonkVerifier::new`, then the storage round trip the contract makes. -/
def refKey (l : HL) (vk_bytes : Slice U8) :
    Result (core.result.Result RV reference_vk.VkLoadError × HL) := do
  let (res, l1) ← reference_vk.new l vk_bytes
  match res with
  | .Err e => ok (.Err e, l1)
  | .Ok v => do
    let sv ← reference_vk.store v
    let w ← reference_vk.reload sv
    ok (.Ok w, l1)

/-! ### The stage lemmas -/

/-- Every stage lemma the end-to-end proof needs, and the relations between stage outputs.
`check_verify_of_stages` uses these fields and nothing else. A stage that reads a log starts from a core log `l1` and
a develop log `l2` with `SameLog l1 l2`. -/
structure Stages where
  /-- The core key and hash hold develop's reloaded verifier (`Vk.CoreVk`, `Vk.RefVk`,
  `Vk.HdrOk`, `FV h vk_hash`). -/
  KeyRel : CK → Fr → RV → Prop
  /-- The key fields `verify` reads directly. -/
  key_fields : ∀ vk h w, KeyRel vk h w →
    vk.log_circuit_size = w.vk.log_circuit_size ∧ 1 ≤ vk.log_circuit_size.val ∧
      vk.log_circuit_size.val ≤ 25 ∧ vk.num_public_inputs = w.vk.num_public_inputs ∧
      vk.pub_inputs_offset = w.vk.pub_inputs_offset
  /-- Key load, store and reload on both sides (`Vk.key_round_trip_stage`). -/
  key : ∀ (l1 l2 : HL), SameLog l1 l2 → Small l1 0 → ∀ (pf : Slice U8),
    verify_checks.stored_key l1 pf ⦃ a ours =>
      refKey l2 pf ⦃ b theirs => SameLog ours theirs ∧ ours.hints = l1.hints ∧
        theirs.hints = l2.hints ∧ Frame l1 ours ∧ Small ours 1 ∧
        match a, b with
        | .Ok (vk, h), .Ok w => KeyRel vk h w
        | .Err e, .Err e' => vkName e = e'
        | _, _ => False ⦄ ⦄

/-! ### Small facts -/

/-- A computation with a postcondition returns a value that satisfies it. -/
theorem spec_ex {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

theorem SameLog.eq {a b : HL} (h : SameLog a b) :
    b.bad = a.bad ∧ b.public_inputs = a.public_inputs ∧ b.answers = a.answers ∧
      b.calls = a.calls := by
  unfold SameLog at h; rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### The composition -/

/-- The core's `verify` from `l1` against develop's `verify` from `l2`. Develop's side runs only
under the hypothesis that every hint the core requested got a correct answer. -/
theorem verify_part (S : Stages) (l1 l2 : HL) (hl : SameLog l1 l2) (hS : Small l1 1)
    (hP : l1.public_inputs.val.length ≤ 2 ^ 31) (vk : CK) (h : Fr) (w : RV)
    (hk : S.KeyRel vk h w) (zk : Bool) (proof : Slice U8) :
    coreVerify l1 zk vk h proof ⦃ rc lc =>
      ∃ Hr, lc.hints.val = l1.hints.val ++ Hr ∧
        (GoodHints l1.answers l1.hints.val.length Hr →
          reference_verify.verify l2 zk w proof l2.public_inputs ⦃ rr lr =>
            lc.calls.val = lr.calls.val ∧ coreOut rc = refOut rr ⦄) ∧
        (¬ GoodHints l1.answers l1.hints.val.length Hr → ∃ e, coreOut rc = .err e) ⦄ := by
  obtain ⟨-, -, -, hc12⟩ := hl.eq
  unfold coreVerify ultrahonk_core.verify.verify reference_verify.verify
  simp only [spec_ok, uncurry'_pair, uncurry_apply_pair]
  exact ⟨[], by simp, fun _ => ⟨by rw [hc12], rfl⟩, fun hg => (hg (good_nil _ _)).elim⟩

end TopOutline
