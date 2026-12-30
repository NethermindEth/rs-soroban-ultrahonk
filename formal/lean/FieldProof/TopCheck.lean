import FieldProof.TopOutline
import FieldProof.ClaimsBase
import FieldProof.ParserCore
import FieldProof.TopTranscript
/-! `check_verify` returns `ok true` for every input, given the stage lemmas (`TopOutline.Stages`).
The comparisons of the claim (`hints_correct`, `same_calls`, `same_outcome`) come first. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace TopOutline

/-! ### Equal calls -/

theorem same_words_self (a : Array U64 4#usize) :
    host_log.same_words a a ⦃ res => res = true ⦄ := by
  unfold host_log.same_words
  step*

theorem same_words_eq (a b : Array U64 4#usize) (h : a = b) :
    host_log.same_words a b ⦃ res => res = true ⦄ := by
  subst h; exact same_words_self a

theorem same_point_list_self (a : Slice Pt) :
    host_log.same_point_list a a ⦃ res => res = true ⦄ := by
  unfold host_log.same_point_list host_log.same_point_list_loop
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply loop.spec_decr_nat (measure := fun (i : Usize) => a.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ a.length)
  · intro i hi
    simp only [host_log.same_point_list_loop.body]
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with Parser.same_point_true x y (by rw [hx, hy]) as ⟨c, hc⟩
      simp only [hc, ite_true]
      step as ⟨j, hj⟩
      constructor <;> scalar_tac
    · simp
  · simp

theorem same_words_list_self (a : Slice W4) :
    host_log.same_words_list a a ⦃ res => res = true ⦄ := by
  unfold host_log.same_words_list host_log.same_words_list_loop
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
  apply loop.spec_decr_nat (measure := fun (i : Usize) => a.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ a.length)
  · intro i hi
    simp only [host_log.same_words_list_loop.body]
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with same_words_eq x y (hx.trans hy.symm) as ⟨c, hc⟩
      simp only [hc, ite_true]
      step as ⟨j, hj⟩
      constructor <;> scalar_tac
    · simp
  · simp

theorem same_call_self (a : host_log.Call) :
    host_log.same_call a a ⦃ res => res = true ⦄ := by
  unfold host_log.same_call
  cases a with
  | Keccak v => exact Tx.same_bytes_true _ _ rfl
  | G1Msm p s => exact Tx.then_true _ _ (same_point_list_self _) (same_words_list_self _)
  | G1Add p q =>
    exact Tx.then_true _ _ (Parser.same_point_true _ _ rfl) (Parser.same_point_true _ _ rfl)
  | G1Mul p s => exact Tx.then_true _ _ (Parser.same_point_true _ _ rfl) (same_words_self _)
  | PairingCheck p q =>
    exact Tx.then_true _ _ (Parser.same_point_true _ _ rfl) (Parser.same_point_true _ _ rfl)

/-- `same_calls` returns `true` on equal lists. -/
theorem same_calls_self (a b : alloc.vec.Vec host_log.Call) (h : a.val = b.val) :
    host_log.same_calls (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)
      ⦃ res => res = true ⦄ := by
  have ha : (alloc.vec.Vec.deref a).val = a.val := by simp [alloc.vec.Vec.deref]
  have hb : (alloc.vec.Vec.deref b).val = b.val := by simp [alloc.vec.Vec.deref]
  apply Vk.same_calls_true
  · show (alloc.vec.Vec.deref a).val.length = (alloc.vec.Vec.deref b).val.length
    rw [ha, hb, h]
  · intro k h1 h2
    have : (alloc.vec.Vec.deref a).val[k] = (alloc.vec.Vec.deref b).val[k] := by
      simp only [ha, hb, h]
    rw [this]
    exact same_call_self _

/-! ### Correct hints -/

theorem r_eq : r = _root_.r := rfl

theorem from_words_val (w : W4) :
    crypto_bigint.uint.Uint.from_words w ⦃ z => u256 z = wordsVal w ⦄ := by
  apply spec_mono (Library.from_words_spec w)
  intro z hz
  rw [Claims.u256_of_words z w hz]
  simp only [Library.wN, Finset.sum_range_succ, Finset.sum_range_zero, Library.W, wordsVal]
  ring

theorem answer_at_spec (a : Slice (Array U8 32#usize)) (i : Usize) :
    verify_checks.answer_at a i ⦃ d =>
      d = a.val.getD i.val (Array.repeat 32#usize 0#u8) ⦄ := by
  unfold verify_checks.answer_at
  dsimp only
  split
  · step as ⟨x, hx⟩
    rw [hx, List.getD_eq_getElem]
  · rw [spec_ok, List.getD_eq_default _ _ (by scalar_tac)]

/-- `hints_correct` decides `GoodHints` from hint 0 on. -/
theorem hints_correct_spec (H : alloc.vec.Vec W4) (answers : host_log.Answers) :
    verify_checks.hints_correct (alloc.vec.Vec.deref H) answers.inverses
      ⦃ b => (b = true ↔ GoodHints answers 0 H.val) ⦄ := by
  unfold verify_checks.hints_correct
  step with Claims.one_spec as ⟨one, hone⟩
  unfold verify_checks.hints_correct_loop
  have hd : (alloc.vec.Vec.deref H).val = H.val := by simp [alloc.vec.Vec.deref]
  apply loop.spec_decr_nat (measure := fun (i : Usize) => H.val.length - i.val)
    (inv := fun (i : Usize) => i.val ≤ H.val.length ∧ ∀ (k : ℕ) (w : W4), k < i.val →
      H.val[k]? = some w → wordsVal w * beNum (answers.inverses.val.getD (0 + k)
        (Array.repeat 32#usize 0#u8)) % r = 1)
  · rintro i ⟨hi, hg⟩
    simp only [verify_checks.hints_correct_loop.body]
    split
    · have hlt : i.val < H.val.length := by scalar_tac
      step as ⟨a, ha⟩
      step with from_words_val a as ⟨u, hu⟩
      step with answer_at_spec as ⟨d, hdv⟩
      step with Tx.decode_spec d as ⟨u1, hu1⟩
      step with Library.mul_mod_spec u u1 as ⟨p, hp⟩
      step with Library.same_spec p one as ⟨b, hb⟩
      have ha' : H.val[i.val]? = some a := by
        rw [ha, ← hd]; exact List.getElem?_eq_getElem (by rw [hd]; exact hlt)
      have key : u256 p = wordsVal a * beNum (answers.inverses.val.getD (0 + i.val)
          (Array.repeat 32#usize 0#u8)) % r := by
        rw [hp, hu, hu1, TopTx.beNum_eq, r_eq, Nat.zero_add, ← hdv, Nat.mul_mod_mod]
      rw [key, hone] at hb
      split
      · rename_i hbt
        step as ⟨j, hj⟩
        refine ⟨by omega, fun k w hk hw => ?_, by omega⟩
        by_cases hki : k < i.val
        · exact hg k w hki hw
        · obtain rfl : k = i.val := by omega
          rw [ha'] at hw
          obtain rfl := Option.some.inj hw
          exact hb.mp hbt
      · rename_i hbf
        simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro hG
        exact hbf (hb.mpr (hG i.val a ha'))
    · simp only [spec_ok, true_iff]
      intro k w hw
      have := (List.getElem?_eq_some_iff.mp hw).1
      exact hg k w (by scalar_tac) hw
  · exact ⟨by simp, fun k w hk => by simp at hk⟩

/-! ### Equal outcomes -/

theorem same_verdict (a : core.result.Result Unit ultrahonk_core.verify.VerifyError)
    (b : core.result.Result Unit reference_error.VerifyError) (h : coreOut a = refOut b) :
    verify_checks.same_outcome (.Ok a) (.Ok b) = ok true := by
  rcases a with _ | e <;> rcases b with _ | f
  · rfl
  · simp [coreOut, refOut] at h
  · simp [coreOut, refOut] at h
  · simp only [coreOut, refOut, Out.err.injEq] at h
    subst h
    cases e <;> rfl

theorem same_key_error (e : ultrahonk_core.vk.VkError) :
    verify_checks.same_outcome (.Err e) (.Err (vkName e)) = ok true := by
  cases e <;> rfl

/-! ### The claim -/

theorem max_bytes : verify_checks.MAX_PUBLIC_INPUT_BYTES ⦃ n => n.val = 2 ^ 31 ⦄ := by
  unfold verify_checks.MAX_PUBLIC_INPUT_BYTES
  have h : (31 : ℕ) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hs : 2 ^ 31 < Usize.size := by scalar_tac
  step as ⟨n, hn⟩
  rw [hn]
  simp only [Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by simpa using hs)

/-- What `refKey` returns, step by step. -/
theorem refKey_err (l l' : HL) (pf : Slice U8) (e : reference_vk.VkLoadError)
    (h : refKey l pf = ok (.Err e, l')) : reference_vk.new l pf = ok (.Err e, l') := by
  unfold refKey at h
  cases hn : reference_vk.new l pf with
  | ret x =>
    obtain ⟨r1, l1⟩ := x
    rw [hn, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    cases r1 with
    | Err e1 => simpa using h
    | Ok v =>
      simp only at h
      cases hs : reference_vk.store v <;> simp only [hs, bind_ok] at h
      · rename_i sv
        cases hr : reference_vk.reload sv <;> simp [hr] at h
      all_goals simp at h
  | _ => rw [hn] at h; simp at h

theorem refKey_ok (l l' : HL) (pf : Slice U8) (w : RV) (h : refKey l pf = ok (.Ok w, l')) :
    ∃ v sv, reference_vk.new l pf = ok (.Ok v, l') ∧ reference_vk.store v = ok sv ∧
      reference_vk.reload sv = ok w := by
  unfold refKey at h
  cases hn : reference_vk.new l pf with
  | ret x =>
    obtain ⟨r1, l1⟩ := x
    rw [hn, bind_ok] at h
    simp only [uncurry_apply_pair] at h
    cases r1 with
    | Err e1 => simp at h
    | Ok v =>
      simp only at h
      cases hs : reference_vk.store v <;> simp only [hs, bind_ok] at h
      · rename_i sv
        cases hr : reference_vk.reload sv <;> simp [hr] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨v, sv, rfl, hs, hr⟩
      all_goals simp at h
  | _ => rw [hn] at h; simp at h

/-- The end-to-end claim, from the stage lemmas only. -/
theorem check_verify_of_stages (S : Stages) (vk_bytes proof pi : Slice U8) (zk : Bool)
    (bad : Slice Pt) (answers : host_log.Answers) :
    verify_checks.check_verify vk_bytes proof pi zk bad answers = ok true := by
  suffices h : verify_checks.check_verify vk_bytes proof pi zk bad answers
      ⦃ res => res = true ⦄ by
    obtain ⟨x, hx, rfl⟩ := spec_ex h
    exact hx
  unfold verify_checks.check_verify
  dsimp only
  step with max_bytes as ⟨m, hm⟩
  split
  · simp
  have hP : pi.val.length ≤ 2 ^ 31 := by scalar_tac
  obtain ⟨l, hnew, hc, hh, hd, hp, hq, hpi, ha⟩ : ∃ l : HL,
      host_log.HostLog.new bad pi answers = ok l ∧ l.calls.val = [] ∧ l.hints.val = [] ∧
        l.digests_used.val = 0 ∧ l.points_used.val = 0 ∧ l.pairings_used.val = 0 ∧
        l.public_inputs = pi ∧ l.answers = answers :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hS0 : Small l 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [hc, hh, hd, hp, hq]
  obtain ⟨⟨a, lk⟩, hka, hk2⟩ := spec_ex (S.key l l (SameLog.refl l) hS0 vk_bytes)
  obtain ⟨⟨b, lk'⟩, hkb, hsk, hkh, -, hkf, hks, hab⟩ := spec_ex hk2
  have hlk : lk.hints.val = [] := by rw [hkh, hh]
  have hans : lk.answers = answers := by rw [hkf.2.2, ha]
  have hpis : lk'.public_inputs = pi := by rw [hsk.eq.2.1, hkf.2.1, hpi]
  rw [hnew, bind_ok, hka, bind_ok]
  simp only [uncurry_apply_pair]
  cases a with
  | Err e =>
    cases b with
    | Ok w => exact hab.elim
    | Err e' =>
      simp only at hab
      subst hab
      dsimp only
      step with hints_correct_spec lk.hints answers as ⟨g, hg⟩
      rw [hlk] at hg
      simp only [hg.mpr (good_nil _ _), ite_true]
      rw [refKey_err _ _ _ _ hkb, bind_ok]
      simp only [uncurry_apply_pair]
      step with same_calls_self lk.calls lk'.calls (by rw [hsk.eq.2.2.2]) as ⟨c, hc'⟩
      simp only [hc', ite_true, same_key_error, spec_ok]
  | Ok vh =>
  obtain ⟨vk, h⟩ := vh
  cases b with
  | Err e' => exact hab.elim
  | Ok w =>
  simp only at hab
  obtain ⟨⟨rc, lc⟩, hva, Hr, hlc, hgood, hbad⟩ := spec_ex (verify_part S lk lk' hsk hks
    (by rw [hkf.2.1, hpi]; exact hP) vk h w hab zk proof)
  rw [hans, hlk, List.length_nil] at hgood hbad
  rw [hlk, List.nil_append] at hlc
  have hv : coreVerify lk zk vk h proof ⦃ x => x = (rc, lc) ⦄ := by rw [hva, spec_ok]
  apply spec_bind hv
  rintro _ rfl
  simp only [uncurry_apply_pair]
  step with hints_correct_spec lc.hints answers as ⟨g, hg⟩
  rw [hlc] at hg
  split
  · rename_i hgt
    obtain ⟨v, sv, hn, hs, hr⟩ := refKey_ok _ _ _ _ hkb
    rw [hpis] at hgood
    obtain ⟨⟨rr, lr⟩, hrv, hcl, ho⟩ := spec_ex (hgood (hg.mp hgt))
    simp only [hn, hs, hr, hrv, bind_ok, uncurry_apply_pair]
    step with same_calls_self lc.calls lr.calls hcl as ⟨c, hc'⟩
    simp only [hc', ite_true, same_verdict _ _ ho, spec_ok]
  · rename_i hgf
    obtain ⟨e, he⟩ := hbad fun h => hgf (hg.mpr h)
    rcases rc with _ | e'
    · simp [coreOut] at he
    · simp

end TopOutline
