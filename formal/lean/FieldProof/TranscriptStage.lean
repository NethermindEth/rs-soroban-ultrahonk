import FieldProof.TranscriptCoreMain
import FieldProof.TranscriptRefMain
import FieldProof.TranscriptHostLog
/-! The transcript stage: from two logs that differ at most in their hints, the core and develop's
transcript make the same Keccak calls and derive the same challenges. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv)
open Rel.Core (FV)
open Claims (U4)

/-- The two logs agree on every field except the hints. -/
def SameLog (a b : host_log.HostLog) : Prop := b = { a with hints := b.hints }

/-- The core's Keccak: the `HostLog` as the transcript's `Keccak`. -/
abbrev KI := host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak

/-- A log at its start has made no hash. -/
theorem rep_start (D : Slice (Array U8 32#usize)) (pi : Slice U8) (L : host_log.HostLog)
    (h : Start D pi L) : Rep D pi L L ⟨[], []⟩ :=
  ⟨h, Frame.refl L, by simp, ⟨[], by simp [kcalls], rfl, rfl⟩, by simp⟩

/-- The digests of `S` from entry `k` on. -/
def shift (S : Slice (Array U8 32#usize)) (k : ℕ) : Slice (Array U8 32#usize) :=
  Slice.from (S.val.drop k) (by have := S.property; simp only [List.length_drop]; omega)

theorem dig_shift (S : Slice (Array U8 32#usize)) (k j : ℕ) :
    dig S (k + j) = dig (shift S k) j := by
  have hl : (shift S k).length = S.length - k := by
    simp [shift, Slice.length, Slice.from_val]
  unfold dig
  by_cases h : k + j < S.length
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    simp only [shift, Slice.from_val, getElem!_pos S.val (k + j) h]
    rw [getElem!_pos _ j (by simp [Slice.length] at h ⊢; omega)]
    simp [List.getElem_drop]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- The core's `a` and develop's `b` hold the same field element, and `a` is valid. -/
def SameFr (a : Array U32 9#usize) (b : U4) : Prop := ∃ v : F, FV a v ∧ RV b v

/-- `SameFr` as the field equation it says. -/
theorem sameFr_iff (a : Array U32 9#usize) (b : U4) :
    SameFr a b ↔ Valid a ∧ u256 b < r ∧ fv a = (u256 b : F) := by
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h3, h2.trans h4.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, ⟨h1, rfl⟩, h2, h3.symm⟩

/-- Every challenge of the two transcripts is the same, and each of the core's is valid. The
public-input delta is not a challenge: `generate_transcript` leaves it at zero. -/
structure SameChal (zk : Bool) (ours : ultrahonk_core.types.Transcript)
    (theirs : reference_transcript.Transcript) : Prop where
  eta : SameFr ours.rel_params.eta theirs.rel_params.eta
  rom : SameFr ours.rel_params.rom_logup_gamma theirs.rel_params.rom_logup_gamma
  beta : SameFr ours.rel_params.beta theirs.rel_params.beta
  gamma : SameFr ours.rel_params.gamma theirs.rel_params.gamma
  alphas : ∀ i < 30, SameFr (ours.alphas.val[i]!) (theirs.alphas.val[i]!)
  gates : ∀ j < 25, SameFr (ours.gate_challenges.val[j]!) (theirs.gate_challenges.val[j]!)
  libra : match ours.libra_challenge, theirs.libra_challenge with
    | none, none => zk = false
    | some a, some b => zk = true ∧ SameFr a b
    | _, _ => False
  us : ∀ j < 25, SameFr (ours.sumcheck_u_challenges.val[j]!) (theirs.sumcheck_u_challenges.val[j]!)
  rho : SameFr ours.rho theirs.rho
  gemini : SameFr ours.gemini_r theirs.gemini_r
  nu : SameFr ours.shplonk_nu theirs.shplonk_nu
  z : SameFr ours.shplonk_z theirs.shplonk_z

/-- Both sides hold the challenges of one model. -/
theorem sameChal_of (D : Slice (Array U8 32#usize)) (zk : Bool) (n : ℕ)
    (ours : ultrahonk_core.types.Transcript) (theirs : reference_transcript.Transcript)
    (ho : CoreT D zk n ours) (ht : RefT D zk n theirs) : SameChal zk ours theirs := by
  obtain ⟨o1, o2, o3, o4, -, o6, o7, o8, o9, o10, o11, o12, o13⟩ := ho
  obtain ⟨t1, t2, t3, t4, t6, t7, t8, t9, t10, t11, t12, t13⟩ := ht
  refine ⟨⟨_, o1, t1⟩, ⟨_, o2, t2⟩, ⟨_, o3, t3⟩, ⟨_, o4, t4⟩, fun i h => ⟨_, o6 i h, t6 i h⟩,
    fun i h => ⟨_, o7 i h, t7 i h⟩, ?_, fun i h => ⟨_, o9 i h, t9 i h⟩, ⟨_, o10, t10⟩,
    ⟨_, o11, t11⟩, ⟨_, o12, t12⟩, ⟨_, o13, t13⟩⟩
  revert o8 t8
  cases ours.libra_challenge <;> cases theirs.libra_challenge <;> simp only
  · exact fun h _ => h
  · rintro h1 ⟨h2, _⟩; simp_all
  · rintro ⟨h1, _⟩ h2; simp_all
  · rintro ⟨h, h1⟩ ⟨_, h2⟩; exact ⟨h, _, h1, h2⟩

/-- Both transcripts hold the challenges of one digest sequence, for the flavour `zk` and `n`
sumcheck rounds. -/
def Challenges (zk : Bool) (n : ℕ) (ours : ultrahonk_core.types.Transcript)
    (theirs : reference_transcript.Transcript) : Prop :=
  ∃ D, CoreT D zk n ours ∧ RefT D zk n theirs

/-- `Challenges` says that every challenge is the same on both sides. -/
theorem Challenges.same {zk : Bool} {n : ℕ} {ours : ultrahonk_core.types.Transcript}
    {theirs : reference_transcript.Transcript} (h : Challenges zk n ours theirs) :
    SameChal zk ours theirs := by
  obtain ⟨D, h1, h2⟩ := h
  exact sameChal_of D zk n ours theirs h1 h2

/-- The transcript makes at most 36 hashes. -/
theorem model_length (D : Slice (Array U8 32#usize)) (pi pf : List U8) (zk : Bool) (V n : ℕ) :
    (model D pi pf zk V n).lens.length = 10 + zb zk + n := by
  unfold model
  simp only [M.step, M.hash, List.length_append, List.length_singleton, sumM_length]
  cases zk <;> simp [preM, M.step, M.hash, zb] <;> omega

/-- `b` is `a` with the Keccak calls of the inputs `ins` appended and their digests used, and
nothing else changed. -/
def Hashed (a : host_log.HostLog) (ins : List (alloc.vec.Vec U8)) (b : host_log.HostLog) : Prop :=
  b = { a with calls := b.calls, digests_used := b.digests_used } ∧
    b.calls.val = a.calls.val ++ kcalls ins ∧
    b.digests_used.val = a.digests_used.val + ins.length

/-- The same hashes from logs that differ at most in hints end in logs that do. -/
theorem Hashed.same {l1 l2 o1 o2 : host_log.HostLog} {ins : List (alloc.vec.Vec U8)}
    (hl : SameLog l1 l2) (h1 : Hashed l1 ins o1) (h2 : Hashed l2 ins o2) : SameLog o1 o2 := by
  obtain ⟨e1, c1, d1⟩ := h1
  obtain ⟨e2, c2, d2⟩ := h2
  unfold SameLog at hl ⊢
  have hc : l2.calls = l1.calls := by rw [hl]
  have hd : l2.digests_used = l1.digests_used := by rw [hl]
  have ec : o2.calls = o1.calls := (alloc.vec.Vec.eq_iff _ _).mpr (by rw [c1, c2, hc])
  have ed : o2.digests_used = o1.digests_used := UScalar.eq_of_val_eq (by rw [d1, d2, hd])
  rw [e2, e1, ec, ed, hl]

/-- What `Rep` says of the logs, without the record. -/
theorem Rep.hashed {D : Slice (Array U8 32#usize)} {pi : Slice U8} {L s : host_log.HostLog} {m : M}
    (h : Rep D pi L s m) : ∃ ins, Hashed L ins s ∧ (ins.map (·.val)).flatten = m.log ∧
      ins.map (·.val.length) = m.lens := by
  obtain ⟨-, ⟨f1, f2, f3, f4, f5, f6⟩, hd, ⟨ins, hc, hf, hl⟩, -⟩ := h
  refine ⟨ins, ⟨?_, hc, by rw [hd, ← hl, List.length_map]⟩, hf, hl⟩
  cases s; cases L; simp_all

/-- The transcript stage. From two logs `l1` and `l2` that differ at most in hints and have room
for 64 more calls and digests, on a proof whose fields `P` holds (`PP`), the core's and develop's
`generate_transcript` hash the same inputs `ins` in the same order, change nothing else in
either log (so request no hint), end in logs that differ at most in hints, and derive the same
challenges. There are at most 64 calls. -/
theorem transcript_stage (l1 l2 : host_log.HostLog) (hl : SameLog l1 l2)
    (hpi : l1.public_inputs.length + 4096 ≤ Usize.max)
    (hd : l1.digests_used.val + 64 ≤ Usize.max) (hcl : l1.calls.val.length + 64 ≤ Usize.max)
    (zk : Bool) (proof : Slice U8) (n : Usize) (hn1 : 1 ≤ n.val) (hn : n.val ≤ 25)
    (hpf : proof.length = 32 * pwords zk n.val)
    (P : reference_transcript.Proof) (hP : PP zk n.val proof.val P)
    (vk : Array U32 9#usize) (u : U4) (hvk : SameFr vk u) :
    ultrahonk_core.transcript.generate_transcript KI l1 zk proof vk n ⦃ ours o1 =>
      reference_transcript.generate_transcript KI l2 P l1.public_inputs u n ⦃ theirs o2 =>
        (∃ ins, ins.length ≤ 64 ∧ Hashed l1 ins o1 ∧ Hashed l2 ins o2) ∧ SameLog o1 o2 ∧
          Challenges zk n.val ours theirs ⦄ ⦄ := by
  obtain ⟨V, hv, hu⟩ := hvk
  have ea : l2.answers = l1.answers := by unfold SameLog at hl; rw [hl]
  have ep : l2.public_inputs = l1.public_inputs := by unfold SameLog at hl; rw [hl]
  have ec : l2.calls = l1.calls := by unfold SameLog at hl; rw [hl]
  have ed : l2.digests_used = l1.digests_used := by unfold SameLog at hl; rw [hl]
  let D := shift l1.answers.digests l1.digests_used.val
  have hst1 : Start D l1.public_inputs l1 := ⟨fun k => dig_shift _ _ _, rfl, hpi, hd, hcl⟩
  have hst2 : Start D l1.public_inputs l2 :=
    ⟨fun k => by rw [ea, ed]; exact dig_shift _ _ _, ep, hpi, by rw [ed]; exact hd,
      by rw [ec]; exact hcl⟩
  have huv : u256 u = V.val := by rw [← hu.2, ZMod.val_natCast_of_lt hu.1]
  apply spec_mono (transcript_core D l1.public_inputs (host_sim D _ l1) l1 (rep_start D _ l1 hst1)
    zk proof n hn1 hn (by rw [hpf]) vk V hv)
  rintro ⟨ours, o1⟩ ⟨hc, hs1⟩
  apply spec_mono (transcript_ref D l1.public_inputs (host_sim D _ l2) l2 (rep_start D _ l2 hst2)
    zk proof.val n hn1 hn hpf P hP u hu.1)
  rintro ⟨theirs, o2⟩ ⟨ht, hs2⟩
  rw [huv] at hs2
  obtain ⟨a, ha, fa, la⟩ := hs1.hashed
  obtain ⟨b, hb, fb, lb⟩ := hs2.hashed
  have e : b = a := ins_unique b a (fb.trans fa.symm) (lb.trans la.symm)
  subst e
  have hln : b.length ≤ 64 := by
    have h := congrArg List.length la
    rw [List.length_map, model_length] at h
    have : zb zk ≤ 1 := by cases zk <;> simp [zb]
    omega
  exact ⟨⟨b, hln, ha, hb⟩, ha.same hl hb, D, hc, ht⟩

end Tx
