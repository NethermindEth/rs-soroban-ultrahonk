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
abbrev CP := ultrahonk_core.proof.Proof host_log.Bytes64
abbrev RP := reference_transcript.Proof
abbrev CT := ultrahonk_core.types.Transcript
abbrev RT := reference_transcript.Transcript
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

/-- The core verifier error that `From<ProofError>` gives. -/
def proofErr : ultrahonk_core.proof.ProofError → ultrahonk_core.verify.VerifyError
  | .ProofLength => .ProofLength
  | .LimbOutOfRange => .LimbOutOfRange
  | .NonCanonicalField => .NonCanonicalField
  | .InvalidPoint => .InvalidPoint
  | .PointAtInfinity => .PointAtInfinity

/-- The develop verifier error of the same name as a public-input error. -/
def piName : ultrahonk_core.public_inputs.PublicInputsError → reference_error.VerifyError
  | .PublicInputsLength => .PublicInputsLength
  | .NonCanonicalField => .NonCanonicalField

/-- The develop verifier error of the same name as a stage error. -/
def checkName : ultrahonk_core.CheckError → reference_error.VerifyError
  | .SumcheckFailed => .SumcheckFailed
  | .GeminiChallengeInSubgroup => .GeminiChallengeInSubgroup
  | .ConsistencyCheckFailed => .ConsistencyCheckFailed
  | .ShpleminiFailed => .ShpleminiFailed

/-- The outcome of the core's pairing fold, as the core's `verify` ends on it. -/
def foldOut : core.result.Result Bool ultrahonk_core.proof.ProofError → Out
  | .Ok true => .accept
  | .Ok false => .err .ShpleminiFailed
  | .Err e => .err (errName (proofErr e))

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

/-- The G1 generator `(1, 2)`, as `ShpleminiDefs.genPoint`. -/
def genPoint : Pt := ((Array.repeat 64#usize 0#u8).set 31#usize 1#u8).set 63#usize 2#u8

/-- `tp` with the public-input delta `d`, as the core's `verify` sets it. -/
def withDelta (tp : CT) (d : Fr) : CT :=
  { tp with rel_params := { tp.rel_params with public_inputs_delta := d } }

/-- `tp` with the public-input delta `d`, as develop's `verify` sets it. -/
def refWithDelta (tp : RT) (d : U4) : RT :=
  { tp with rel_params := { tp.rel_params with public_inputs_delta := d } }

/-- The core's `P0` or error is develop's, and the core's negated `kzg` is develop's `P1`
(`Shplemini.SameResult`, 8b19151). -/
def SameResult (kzg : Pt) (a : core.result.Result Pt ultrahonk_core.CheckError)
    (b : core.result.Result (Pt × Pt) reference_error.VerifyError) : Prop :=
  match a with
  | .Ok p0 => ∃ p1, b = .Ok (p0, p1) ∧ ∀ h : HL, ultrahonk_core.verify.negate HI h kzg = ok p1
  | .Err e => b = .Err (checkName e)

/-- The Shplemini stage's conclusion (`Shplemini.Joined`, 8b19151). -/
def Joined (kzg : Pt) (l1 l2 : HL) (a : core.result.Result Pt ultrahonk_core.CheckError)
    (ours : HL) (b : core.result.Result (Pt × Pt) reference_error.VerifyError)
    (theirs : HL) : Prop :=
  ∃ H, ours.hints.val = l1.hints.val ++ H ∧ theirs.hints = l2.hints ∧
    (GoodHints l1.answers l1.hints.val.length H →
      (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
      SameLog ours theirs ∧ SameResult kzg a b) ∧
    (¬ GoodHints l1.answers l1.hints.val.length H →
      a = .Err .ShpleminiFailed ∧ ours = { l1 with hints := ours.hints })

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
  /-- Both parsers accepted `pf` for `zk` and `log_n` and hold the same values
  (`Parser.CoreOut`, `Parser.RefOut`, and develop's decoding `PP` the transcript reads). -/
  ProofRel : Bool → Usize → Slice U8 → CP → RP → Prop
  /-- The public inputs passed both checks (`PublicInputs.LenOk`, `Parser.Canon`). -/
  PiOk : Slice U8 → U64 → Prop
  /-- Both transcripts hold the same challenges, each of the core's valid (`CoreT`, `RefT`), for the
  flavour and `log_n`. -/
  TxRel : Bool → Usize → CT → RT → Prop
  /-- The deltas are equal and the core's is valid. -/
  DeltaRel : Fr → U4 → Prop
  /-- The key fields `verify` reads directly. -/
  key_fields : ∀ vk h w, KeyRel vk h w →
    vk.log_circuit_size = w.vk.log_circuit_size ∧ 1 ≤ vk.log_circuit_size.val ∧
      vk.log_circuit_size.val ≤ 25 ∧ vk.num_public_inputs = w.vk.num_public_inputs ∧
      vk.pub_inputs_offset = w.vk.pub_inputs_offset
  /-- `Proof::empty` of the zero point returns. -/
  empty_ok : ∃ out, ultrahonk_core.proof.Proof.empty host_log.Bytes64.Insts.CoreCloneClone
    (Array.repeat 64#usize 0#u8) = ok out
  /-- `whole_words` returns. -/
  words_ok : ∀ pi : Slice U8, ∃ v, reference_verify.whole_words pi = ok v
  /-- `generator_bytes` is `(1, 2)`. -/
  gen_ok : ultrahonk_core.verify.generator_bytes = ok genPoint
  /-- Key load, store and reload on both sides (`Vk.key_round_trip_stage`). -/
  key : ∀ (l1 l2 : HL), SameLog l1 l2 → Small l1 0 → ∀ (pf : Slice U8),
    verify_checks.stored_key l1 pf ⦃ a ours =>
      refKey l2 pf ⦃ b theirs => SameLog ours theirs ∧ ours.hints = l1.hints ∧
        theirs.hints = l2.hints ∧ Frame l1 ours ∧ Small ours 1 ∧
        match a, b with
        | .Ok (vk, h), .Ok w => KeyRel vk h w
        | .Err e, .Err e' => vkName e = e'
        | _, _ => False ⦄ ⦄
  /-- Proof parse (`Parser.load_proof_spec`, `Parser.ref_load_proof_spec`): no log change. -/
  parse : ∀ (l1 l2 : HL), SameLog l1 l2 → ∀ (zk : Bool) (n : Usize) (pf : Slice U8) (out : CP),
    1 ≤ n.val → n.val ≤ 25 →
    ultrahonk_core.proof.Proof.empty host_log.Bytes64.Insts.CoreCloneClone
      (Array.repeat 64#usize 0#u8) = ok out →
    ultrahonk_core.proof.load_proof CI l1 zk n pf out ⦃ a cp =>
      reference_proof.load_proof CC l2 zk n pf ⦃ b =>
        match a, b with
        | .Ok (), .Ok rp => ProofRel zk n pf cp rp
        | .Err e, .Err e' => errName (proofErr e) = e'
        | _, _ => False ⦄ ⦄
  /-- Public-input check (`PublicInputs.check_stage`): no log change. -/
  pi : ∀ (l1 l2 : HL), SameLog l1 l2 → ∀ (n : U64) (vk : reference_shplemini.VerificationKey),
    vk.num_public_inputs = n →
    ultrahonk_core.public_inputs.check_public_inputs PI l1 n ⦃ a =>
      reference_public_inputs.public_inputs_valid l2.public_inputs vk ⦃ b =>
        match a, b with
        | .Ok (), .Ok () => PiOk l1.public_inputs n
        | .Err e, .Err e' => piName e = e'
        | _, _ => False ⦄ ⦄
  /-- Transcript: the same hash calls, no hint. The bound is the guard of `check_verify`. -/
  tx : ∀ (l1 l2 : HL), SameLog l1 l2 → l1.public_inputs.val.length ≤ 2 ^ 31 →
    ∀ (B : ℕ), Small l1 B → B ≤ 10000 →
    ∀ zk n pf cp rp vk h w, ProofRel zk n pf cp rp → KeyRel vk h w →
    PiOk l1.public_inputs vk.num_public_inputs → n.val = vk.log_circuit_size.val →
    ultrahonk_core.transcript.generate_transcript KI l1 zk pf h n ⦃ tp ours =>
      reference_transcript.generate_transcript KI l2 rp l2.public_inputs w.vk_hash n
        ⦃ tp' theirs =>
        Frame l1 ours ∧ ours.hints = l1.hints ∧ theirs.hints = l2.hints ∧
        SameLog ours theirs ∧
        (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
        Small ours (B + 1000) ∧ TxRel zk n tp tp' ⦄ ⦄
  /-- Public-input delta: no call, at most one hint on the core side. A wrong hint rejects. -/
  delta : ∀ (l1 l2 : HL), SameLog l1 l2 → ∀ (B : ℕ), Small l1 B → B ≤ 10000 →
    ∀ zk n pf cp rp tp tp' vk h w (v : alloc.vec.Vec (Array U8 32#usize)),
    ProofRel zk n pf cp rp → TxRel zk n tp tp' → KeyRel vk h w →
    PiOk l1.public_inputs vk.num_public_inputs →
    reference_verify.whole_words l2.public_inputs = ok v →
    ultrahonk_core.public_inputs.compute_public_input_delta HI PI l1 cp.pairing_point_object
      tp.rel_params.beta tp.rel_params.gamma vk.pub_inputs_offset ⦃ d ours =>
      reference_public_inputs.compute_public_input_delta (alloc.vec.Vec.deref v)
        rp.pairing_point_object tp'.rel_params.beta tp'.rel_params.gamma
        w.vk.pub_inputs_offset ⦃ d' =>
        ∃ H, SameLog ours l2 ∧ ours.hints.val = l1.hints.val ++ H ∧ Frame l1 ours ∧
          Small ours (B + 1000) ∧
          (GoodHints l1.answers l1.hints.val.length H →
            match d, d' with
            | some x, .Ok y => DeltaRel x y
            | none, .Err e => e = .InvertOfZero
            | _, _ => False) ∧
          (¬ GoodHints l1.answers l1.hints.val.length H → d = none) ⦄ ⦄
  /-- Sumcheck: no log on either side. -/
  sumcheck : ∀ zk n pf cp rp tp tp' d d' vk h w,
    ProofRel zk n pf cp rp → TxRel zk n tp tp' → DeltaRel d d' → KeyRel vk h w →
    n.val = vk.log_circuit_size.val →
    ultrahonk_core.verify.sumcheck cp (withDelta tp d) n ⦃ a =>
      reference_sumcheck.verify_sumcheck rp (refWithDelta tp' d') w.vk ⦃ b =>
        match a, b with
        | .Ok (), .Ok () => True
        | .Err e, .Err e' => checkName e = e'
        | _, _ => False ⦄ ⦄
  /-- Shplemini, P0 and P1 (`Shplemini.shplemini_stage`, 8b19151, with its `href`). -/
  shplemini : ∀ (l1 l2 : HL), SameLog l1 l2 → ∀ (B : ℕ), Small l1 B → B ≤ 10000 →
    ∀ zk n pf cp rp tp tp' d d' vk h w, ProofRel zk n pf cp rp → TxRel zk n tp tp' →
    DeltaRel d d' → KeyRel vk h w → n.val = vk.log_circuit_size.val →
    ultrahonk_core.shplemini.verify_shplemini HI l1 cp vk.log_circuit_size vk.commitments
      (withDelta tp d) genPoint ⦃ a ours =>
      reference_shplemini.verify_shplemini l2 rp w.vk (refWithDelta tp' d') ⦃ b theirs =>
        Joined cp.kzg_quotient l1 l2 a ours b theirs ∧ Frame l1 ours ∧
          Small ours (B + 1000) ⦄ ⦄
  /-- Pairing fold (`Fold.fold_stage`, ced886c), from two logs. -/
  fold : ∀ (l1 l2 : HL), SameLog l1 l2 → ∀ (B : ℕ), Small l1 B → B ≤ 10000 →
    ∀ zk n pf cp rp, ProofRel zk n pf cp rp → ∀ p0 p1 : Pt,
    ultrahonk_core.pairing.fold_and_check_pairing HI l1 cp.pairing_point_object p0 p1
      ⦃ a ours =>
      reference_pairing.fold_and_check_pairing l2 rp.pairing_point_object p0 p1 ⦃ b theirs =>
        SameLog ours theirs ∧ ours.hints = l1.hints ∧
        (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
        foldOut a = refOut b ⦄ ⦄

/-! ### Small facts -/

/-- A computation with a postcondition returns a value that satisfies it. -/
theorem spec_ex {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ x => P x ⦄) :
    ∃ x, m = ok x ∧ P x := by
  cases m <;> simp_all

theorem SameLog.eq {a b : HL} (h : SameLog a b) :
    b.bad = a.bad ∧ b.public_inputs = a.public_inputs ∧ b.answers = a.answers ∧
      b.calls = a.calls := by
  unfold SameLog at h; rw [h]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem pfb (l : HL) (x : Pt) :
    host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.point_from_bytes l x = ok x := rfl

theorem max_log : UScalar.cast .U64 ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N = 25#u64 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
    simp only [ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N]; decide)]
  simp only [ultrahonk_core.types.CONST_PROOF_SIZE_LOG_N]
  rfl

theorem usize_big (x : U64) (hx : x.val ≤ 25) : x.val < 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.numBits, h] <;> omega

theorem cast_val (x : U64) (hx : x.val ≤ 25) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_big x hx)

theorem to_usize_small (x : U64) (hx : x.val ≤ 25) :
    reference_verify.to_usize x = ok (some (UScalar.cast .Usize x)) := by
  unfold reference_verify.to_usize
  have h2 : UScalar.cast .U64 (UScalar.cast .Usize x) = x := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [cast_val x hx]; scalar_tac),
      cast_val x hx]
  simp [lift, h2]

theorem from_proof (e : ultrahonk_core.proof.ProofError) :
    ultrahonk_core.verify.VerifyError.Insts.CoreConvertFromProofError.from e =
      ok (proofErr e) := by
  cases e <;> rfl

theorem from_pi_name (e : ultrahonk_core.public_inputs.PublicInputsError) :
    ∃ ve, ultrahonk_core.verify.VerifyError.Insts.CoreConvertFromPublicInputsError.from e =
      ok ve ∧ errName ve = piName e := by
  cases e <;> exact ⟨_, rfl, rfl⟩

theorem from_check_name (e : ultrahonk_core.CheckError) :
    ∃ ve, ultrahonk_core.verify.VerifyError.Insts.CoreConvertFromCheckError.from e = ok ve ∧
      errName ve = checkName e := by
  cases e <;> exact ⟨_, rfl, rfl⟩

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
  obtain ⟨-, hpi12, -, hc12⟩ := hl.eq
  obtain ⟨hlcs, hlo, hhi, hnpi, -⟩ := S.key_fields vk h w hk
  have hn : ¬ (vk.log_circuit_size > 25#u64) := by intro hc; scalar_tac
  have hnv : (UScalar.cast .Usize vk.log_circuit_size).val = vk.log_circuit_size.val :=
    cast_val _ hhi
  obtain ⟨out, hout⟩ := S.empty_ok
  unfold coreVerify ultrahonk_core.verify.verify reference_verify.verify
  rw [max_log, ← hlcs, to_usize_small _ hhi]
  simp only [lift, bind_ok, bind_tc_ok, ite_eq_right hn]
  simp only [pfb, bind_ok, bind_tc_ok, hout]
  -- Proof parse.
  obtain ⟨⟨a, cp⟩, hpa, hp2⟩ := spec_ex (S.parse l1 l2 hl zk
    (UScalar.cast .Usize vk.log_circuit_size) proof out (by rw [hnv]; omega) (by rw [hnv]; omega) hout)
  obtain ⟨b, hpb, hp3⟩ := spec_ex hp2
  rw [hpa, hpb]
  simp only [bind_ok, bind_tc_ok, uncurry'_pair, uncurry_apply_pair]
  cases a with
  | Err e =>
    cases b with
    | Ok rp => exact hp3.elim
    | Err e' =>
      simp only at hp3
      subst hp3
      simp only [from_proof, bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      exact ⟨[], by simp, fun _ => ⟨by rw [hc12], rfl⟩, fun hg => (hg (good_nil _ _)).elim⟩
  | Ok u =>
  cases b with
  | Err e' => exact hp3.elim
  | Ok rp =>
  cases u
  simp only at hp3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry'_pair,
    uncurry_apply_pair]
  -- Public inputs.
  obtain ⟨a1, hqa, hq2⟩ := spec_ex (S.pi l1 l2 hl vk.num_public_inputs w.vk hnpi.symm)
  obtain ⟨b1, hqb, hq3⟩ := spec_ex hq2
  rw [hqa, hqb]
  simp only [bind_ok, bind_tc_ok, uncurry'_pair, uncurry_apply_pair]
  cases a1 with
  | Err e =>
    cases b1 with
    | Ok u => exact hq3.elim
    | Err e' =>
      simp only at hq3
      subst hq3
      obtain ⟨ve, hve, hn'⟩ := from_pi_name e
      simp only [hve, bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      exact ⟨[], by simp, fun _ => ⟨by rw [hc12], by simp [coreOut, refOut, hn']⟩,
        fun hg => (hg (good_nil _ _)).elim⟩
  | Ok u =>
  cases b1 with
  | Err e' => exact hq3.elim
  | Ok u' =>
  cases u
  cases u'
  simp only at hq3
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry'_pair,
    uncurry_apply_pair]
  -- Transcript.
  obtain ⟨⟨tp, lt⟩, hta, ht2⟩ := spec_ex (S.tx l1 l2 hl hP 1 hS (by norm_num) zk _ proof cp rp vk h
    w hp3 hk hq3 hnv)
  obtain ⟨⟨tp', lt'⟩, htb, ht3⟩ := spec_ex ht2
  obtain ⟨hft, hth, -, hst, -, hsmt, htx⟩ := ht3
  obtain ⟨v, hv⟩ := S.words_ok l2.public_inputs
  have hpt : lt.public_inputs = l1.public_inputs := hft.2.1
  have hans_t : lt.answers = l1.answers := hft.2.2
  have hpt' : lt'.public_inputs = l2.public_inputs := by rw [hst.eq.2.1, hpt, hpi12]
  -- Public-input delta.
  obtain ⟨⟨d, ld⟩, hda, hd2⟩ := spec_ex (S.delta lt lt' hst (1 + 1000) hsmt (by norm_num) zk _
    proof cp rp tp tp' vk h w v hp3 htx hk (by rw [hpt]; exact hq3) (by rw [hpt']; exact hv))
  obtain ⟨d', hdb, H, hsd, hldh, hfd, hsmd, hgood, hbad⟩ := spec_ex hd2
  simp only [hta, htb, hv, hda, hdb, bind_ok, bind_tc_ok, uncurry'_pair, uncurry_apply_pair]
  have hlen : ld.hints.val.length = l1.hints.val.length + H.length := by
    rw [hldh, hth, List.length_append]
  have hansd : ld.answers = l1.answers := by rw [hfd.2.2, hans_t]
  by_cases hG : GoodHints lt.answers lt.hints.val.length H
  swap
  · have hd0 := hbad hG
    subst hd0
    simp only [spec_ok, uncurry'_pair, uncurry_apply_pair]
    refine ⟨H, by rw [hldh, hth], fun hg => ?_, fun _ => ⟨_, rfl⟩⟩
    rw [hans_t, hth] at hG
    exact (hG hg).elim
  have hm := hgood hG
  have hGl : GoodHints l1.answers l1.hints.val.length H := by rwa [hans_t, hth] at hG
  cases d with
  | none =>
    cases d' with
    | Ok y => exact hm.elim
    | Err e' =>
      simp only at hm
      subst hm
      simp only [spec_ok, uncurry'_pair, uncurry_apply_pair, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      exact ⟨H, by rw [hldh, hth], fun _ => ⟨by rw [hsd.eq.2.2.2], rfl⟩,
        fun hg => (hg hGl).elim⟩
  | some x =>
  cases d' with
  | Err e' => exact hm.elim
  | Ok y =>
  simp only at hm
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry'_pair,
    uncurry_apply_pair]
  -- Sumcheck.
  obtain ⟨a2, hsa, hs2⟩ :=
    spec_ex (S.sumcheck zk _ proof cp rp tp tp' x y vk h w hp3 htx hm hk hnv)
  obtain ⟨b2, hsb, hs3⟩ := spec_ex hs2
  simp only [refWithDelta] at hsb
  simp only [withDelta] at hsa
  simp only [hsa, hsb, bind_ok, bind_tc_ok, uncurry'_pair, uncurry_apply_pair]
  cases a2 with
  | Err e =>
    cases b2 with
    | Ok u => exact hs3.elim
    | Err e' =>
      simp only at hs3
      subst hs3
      obtain ⟨ve, hve, hn'⟩ := from_check_name e
      simp only [hve, bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]
      exact ⟨H, by rw [hldh, hth], fun _ => ⟨by rw [hsd.eq.2.2.2],
        by simp [coreOut, refOut, hn']⟩, fun hg => (hg hGl).elim⟩
  | Ok u =>
  cases b2 with
  | Err e' => exact hs3.elim
  | Ok u' =>
  cases u
  cases u'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, uncurry'_pair,
    uncurry_apply_pair]
  -- Shplemini, P0 and P1.
  obtain ⟨⟨a3, ls⟩, hsha, hsh2⟩ := spec_ex (S.shplemini ld lt' hsd (1 + 1000 + 1000) hsmd
    (by norm_num) zk _ proof cp rp tp tp' x y vk h w hp3 htx hm hk hnv)
  obtain ⟨⟨b3, ls'⟩, hshb, hJ, -, hsms⟩ := spec_ex hsh2
  simp only [refWithDelta] at hshb
  simp only [withDelta] at hsha
  simp only [S.gen_ok, pfb, hsha, hshb, bind_ok, bind_tc_ok, uncurry'_pair, uncurry_apply_pair]
  obtain ⟨H2, hls, -, hJg, hJb⟩ := hJ
  have hhs : ls.hints.val = l1.hints.val ++ (H ++ H2) := by
    rw [hls, hldh, hth, List.append_assoc]
  by_cases hG2 : GoodHints ld.answers ld.hints.val.length H2
  swap
  · obtain ⟨ha3, -⟩ := hJb hG2
    subst ha3
    obtain ⟨ve, hve, -⟩ := from_check_name .ShpleminiFailed
    simp only [hve, bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine ⟨H ++ H2, hhs, fun hg => ?_, fun _ => ⟨_, rfl⟩⟩
    exfalso
    apply hG2
    rw [hansd, hlen]
    exact ((good_append _ _ _ _).mp hg).2
  have good_all : GoodHints l1.answers l1.hints.val.length (H ++ H2) :=
    (good_append _ _ _ _).mpr ⟨hGl, by rw [← hansd, ← hlen]; exact hG2⟩
  obtain ⟨-, hsl, hsr⟩ := hJg hG2
  cases a3 with
  | Err e =>
    simp only [SameResult] at hsr
    subst hsr
    obtain ⟨ve, hve, hn'⟩ := from_check_name e
    simp only [hve, bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from]
    exact ⟨H ++ H2, hhs, fun _ => ⟨by rw [hsl.eq.2.2.2], by simp [coreOut, refOut, hn']⟩,
      fun hg => (hg good_all).elim⟩
  | Ok p0 =>
  obtain ⟨p1, hb3, hneg⟩ := hsr
  subst hb3
  simp only [hneg, bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  -- Pairing fold.
  obtain ⟨⟨a4, lf⟩, hfa, hf2⟩ := spec_ex (S.fold ls ls' hsl (1 + 1000 + 1000 + 1000) hsms
    (by norm_num) zk _ proof cp rp hp3 p0 p1)
  obtain ⟨⟨b4, lf'⟩, hfb, hsf, hfh, -, hfo⟩ := spec_ex hf2
  simp only [hfa, hfb, bind_ok, bind_tc_ok, uncurry'_pair, uncurry_apply_pair]
  have hhf : lf.hints.val = l1.hints.val ++ (H ++ H2) := by rw [hfh, hhs]
  cases a4 with
  | Err e =>
    simp only [from_proof, bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨H ++ H2, hhf, fun _ => ⟨by rw [hsf.eq.2.2.2], by rw [← hfo]; rfl⟩,
      fun hg => (hg good_all).elim⟩
  | Ok bb =>
    cases bb <;> simp only [bind_ok, bind_tc_ok, spec_ok, uncurry'_pair, uncurry_apply_pair,
      core.result.Result.Insts.CoreOpsTry.branch, ite_true, ite_false, Bool.false_eq_true] <;>
      exact ⟨H ++ H2, hhf, fun _ => ⟨by rw [hsf.eq.2.2.2], by rw [← hfo]; rfl⟩,
        fun hg => (hg good_all).elim⟩

end TopOutline
