import FieldProof.ClaimsParser
/-! A hash of `HostLog` in `src/host_log.rs`, which
appends one call and returns the next digest. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Vk

open Parser (Pts Z64)
open Tx (seg dig)

/-- The core's point operations of a `HostLog`. -/
abbrev LC := host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64

/-- The reference's point check of a `HostLog`. -/
abbrev LR := host_log.HostLog.Insts.Field_proofReference_proofCurveCheck

/-- `log'` is `log` after one hash of `x`. -/
def Hashed (log log' : host_log.HostLog) (x : List U8) : Prop :=
  log'.bad = log.bad ∧ log'.public_inputs = log.public_inputs ∧ log'.answers = log.answers ∧
  log'.digests_used.val = log.digests_used.val + 1 ∧ log'.hints = log.hints ∧
  log'.points_used = log.points_used ∧ log'.pairings_used = log.pairings_used ∧
  ∃ v : alloc.vec.Vec U8, v.val = x ∧ log'.calls.val = log.calls.val ++ [host_log.Call.Keccak v]

/-- Two logs that differ at most in the inverse hints, which only the core requests. -/
def SameLog (a b : host_log.HostLog) : Prop := b = { a with hints := b.hints }

/-- After one hash of the same bytes, two logs still differ at most in their hints. -/
theorem Hashed.same {l1 l2 a b : host_log.HostLog} {x : List U8} (hl : SameLog l1 l2)
    (ha : Hashed l1 a x) (hb : Hashed l2 b x) : SameLog a b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, v, hv, hc⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, w, hw, hd⟩ := hb
  unfold SameLog at hl ⊢
  have k1 : l2.bad = l1.bad := by rw [hl]
  have k2 : l2.public_inputs = l1.public_inputs := by rw [hl]
  have k3 : l2.answers = l1.answers := by rw [hl]
  have k4 : l2.digests_used = l1.digests_used := by rw [hl]
  have k6 : l2.points_used = l1.points_used := by rw [hl]
  have k7 : l2.pairings_used = l1.pairings_used := by rw [hl]
  have k8 : l2.calls = l1.calls := by rw [hl]
  have hvw : v = w := alloc.vec.Vec.ext _ _ (hv.trans hw.symm)
  have e1 : b.bad = a.bad := by rw [b1, a1, k1]
  have e2 : b.public_inputs = a.public_inputs := by rw [b2, a2, k2]
  have e3 : b.answers = a.answers := by rw [b3, a3, k3]
  have e4 : b.digests_used = a.digests_used := UScalar.eq_of_val_eq (by rw [b4, a4, k4])
  have e6 : b.points_used = a.points_used := by rw [b6, a6, k6]
  have e7 : b.pairings_used = a.pairings_used := by rw [b7, a7, k7]
  have e8 : b.calls = a.calls := alloc.vec.Vec.ext _ _ (by rw [hd, hc, k8, hvw])
  rw [← e1, ← e2, ← e3, ← e4, ← e6, ← e7, ← e8]

/-- A hash of `x` appends the call and returns the next digest. -/
theorem keccak_spec (log : host_log.HostLog) (x : Slice U8)
    (hc : log.calls.val.length < Usize.max) (hd : log.digests_used.val < Usize.max) :
    host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.keccak log x ⦃ d log' =>
      d = dig log.answers.digests log.digests_used.val ∧ Hashed log log' x.val ⦄ := by
  unfold host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.keccak host_log.HostLog.keccak_vec
    host_log.digest_at
  step with Tx.extend_spec (alloc.vec.Vec.new U8) x (by simp) as ⟨v, hv⟩
  step with alloc.vec.Vec.push_spec log.calls _ hc as ⟨c, hcv⟩
  apply spec_bind (Pₘ := fun d => d = dig log.answers.digests log.digests_used.val)
  · split
    · step as ⟨a, ha⟩
      unfold dig
      rw [ite_eq_left (by scalar_tac), ha, getElem!_pos _ _ (by scalar_tac)]
    · simp only [spec_ok]
      unfold dig
      rw [ite_eq_right (by scalar_tac)]
  · intro d hdg
    step as ⟨i, hi⟩
    exact ⟨hdg, rfl, rfl, rfl, hi, rfl, rfl, rfl, v, by simpa using hv, hcv⟩

/-- `same_calls` returns `true` on lists of one length whose entries are the same calls. -/
theorem same_calls_true (a b : Slice host_log.Call) (hl : a.length = b.length)
    (h : ∀ k (h1 : k < a.val.length) (h2 : k < b.val.length),
      host_log.same_call a.val[k] b.val[k] ⦃ res => res = true ⦄) :
    host_log.same_calls a b ⦃ res => res = true ⦄ := by
  unfold host_log.same_calls host_log.same_calls_loop
  dsimp only
  split
  · rename_i hne
    exfalso
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (by scalar_tac)
  apply loop.spec_decr_nat (measure := fun (i : Usize) => b.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ b.length)
  · intro i hi
    simp only [host_log.same_calls_loop.body]
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have := h i.val (by scalar_tac) (by scalar_tac)
      rw [← hx, ← hy] at this
      step with this as ⟨c, hc⟩
      simp only [hc, ite_true]
      step as ⟨j, hj⟩
      constructor <;> scalar_tac
    · simp
  · simp

/-- The parser stage from two logs that differ at most in their hints. Both parsers only read
their log, so the logs after the stage are `l1` and `l2`. -/
theorem load_proof_stage (l1 l2 : host_log.HostLog) (hl : SameLog l1 l2) (zk : Bool) (n : Usize)
    (pf : Slice U8) (ours : Parser.CP) (hE : Parser.Empty0 ours) :
    ultrahonk_core.proof.load_proof LC l1 zk n pf ours ⦃ r ours1 =>
      reference_proof.load_proof LR l2 zk n pf ⦃ r1 =>
        Parser.SameLoad zk n.val pf.val r ours1 r1 ⦄ ⦄ := by
  exact Parser.load_proof_both l1 l2 (by rw [hl]) zk n pf ours hE

end Vk
