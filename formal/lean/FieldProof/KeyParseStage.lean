import FieldProof.VkCoreStore
import FieldProof.VkStore
/-! The key and parser stages in the shape the whole-verifier theorem uses: the key path of the
optimised contract against develop's load, store and reload, and the two proof parsers from the
same empty proof. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Vk

open Rel.Core (FV)

/-- Develop's `UltraHonkVerifier::new`, then the storage round trip the contract makes. -/
def refKey (l : host_log.HostLog) (vk_bytes : Slice U8) :
    Result (core.result.Result reference_vk.Verifier reference_vk.VkLoadError × host_log.HostLog) := do
  let (res, l1) ← reference_vk.new l vk_bytes
  match res with
  | .Err e => ok (.Err e, l1)
  | .Ok v => do
    let sv ← reference_vk.store v
    let w ← reference_vk.reload sv
    ok (.Ok w, l1)

/-- The core key `vk` and hash `h`, and develop's verifier `w`, hold the accepted key `pf`. -/
def KeyRel (pf : List U8) (vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64)
    (h : ultrahonk_core.field.Fr) (w : reference_vk.Verifier) : Prop :=
  HdrOk pf ∧ CoreVk pf vk ∧ RefVk pf w.vk ∧ FV h (u256 w.vk_hash : Sumcheck.F) ∧
    u256 w.vk_hash < r

/-- The header fields of a related key: equal on both sides and in range. -/
theorem KeyRel.fields {pf : List U8} {vk : ultrahonk_core.vk.VerificationKey host_log.Bytes64}
    {h : ultrahonk_core.field.Fr} {w : reference_vk.Verifier} (hk : KeyRel pf vk h w) :
    vk.log_circuit_size = w.vk.log_circuit_size ∧ 1 ≤ vk.log_circuit_size.val ∧
      vk.log_circuit_size.val ≤ 25 ∧ vk.num_public_inputs = w.vk.num_public_inputs ∧
      vk.pub_inputs_offset = w.vk.pub_inputs_offset := by
  obtain ⟨⟨-, -, -, h1, h2, -, -⟩, ⟨a0, a1, a2, -⟩, ⟨b0, b1, b2, -⟩, -, -⟩ := hk
  exact ⟨UScalar.eq_of_val_eq (a0.trans b0.symm), by omega, by omega,
    UScalar.eq_of_val_eq (a1.trans b1.symm), UScalar.eq_of_val_eq (a2.trans b2.symm)⟩

/-- The key stage: the core loads, stores and reloads the key as the optimised contract does, and
develop's `new` loads it and its contract stores and reloads it. From two logs that differ at most
in their hints, both give the error of the same name or related keys, and append the same calls. -/
theorem key_round_trip_stage (l1 l2 : host_log.HostLog) (hl : SameLog l1 l2) (pf : Slice U8)
    (hc : l1.calls.val.length < Usize.max) (hd : l1.digests_used.val < Usize.max) :
    verify_checks.stored_key l1 pf ⦃ ours log1 =>
      refKey l2 pf ⦃ theirs log2 =>
        SameLog log1 log2 ∧ log1.hints = l1.hints ∧ log2.hints = l2.hints ∧
        match ours, theirs with
        | .Ok (vk, h), .Ok w => Hashed l1 log1 pf.val ∧ KeyRel pf.val vk h w
        | .Err e, .Err e' => log1 = l1 ∧ e = toVE e'
        | _, _ => False ⦄ ⦄ := by
  apply spec_mono (key_stage l1 l2 hl pf hc hd)
  rintro ⟨a, log1⟩ ha
  simp only [uncurry'] at ha ⊢
  unfold refKey
  apply spec_bind ha
  rintro ⟨b, log2⟩ ⟨hs, h1, h2, hm⟩
  rcases a with ⟨vk, h⟩ | e <;> rcases b with v | e'
  · obtain ⟨hh, hcv, hrv, hok, hf, hlt⟩ := hm
    obtain ⟨r0, r1, r2, r3⟩ := hrv
    apply spec_bind (reload_store_spec v hlt)
    intro sv hsv
    apply spec_bind hsv
    rintro w ⟨w0, w1, w2, w3, w4⟩
    simp only [spec_ok, uncurry']
    exact ⟨hs, h1, h2, hh, hok, hcv, ⟨by rw [w0, r0], by rw [w1, r1], by rw [w2, r2],
      fun k hk => (w3 k hk).trans (r3 k hk)⟩, by rw [w4]; exact hf, by rw [w4]; exact hlt⟩
  · exact hm.elim
  · exact hm.elim
  · refine (spec_ok _).mpr ?_
    exact ⟨hs, h1, h2, hm⟩

/-- The parser stage from the empty proof that the core's `verify` starts with. -/
theorem parse_stage (l1 l2 : host_log.HostLog) (hl : SameLog l1 l2) (zk : Bool) (n : Usize)
    (pf : Slice U8) (out : Parser.CP)
    (ho : ultrahonk_core.proof.Proof.empty host_log.Bytes64.Insts.CoreCloneClone
      (Array.repeat 64#usize 0#u8) = ok out) :
    ultrahonk_core.proof.load_proof LC l1 zk n pf out ⦃ r ours1 =>
      reference_proof.load_proof LR l2 zk n pf ⦃ r1 =>
        Parser.SameLoad zk n.val pf.val r ours1 r1 ⦄ ⦄ := by
  have h := Parser.empty_spec
  rw [ho] at h
  exact load_proof_stage l1 l2 hl zk n pf out (by simpa using h)

end Vk
