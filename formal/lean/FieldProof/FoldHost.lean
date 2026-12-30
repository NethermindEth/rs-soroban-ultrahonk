import FieldProof.ClaimsParser
/-! Specs of the recording host `HostLog` in `src/host_log.rs`: each logged call appends its
`Call` and returns the next answer of its kind. They hold from any log with room for the calls,
so a stage spec built on them composes with the stages before it. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

abbrev HL := host_log.HostLog

/-- Digest answer `i`, or zeros past the end. -/
def dAt (a : Slice (Array U8 32#usize)) (i : ℕ) : Array U8 32#usize :=
  if h : i < a.length then a.val[i] else Array.repeat 32#usize 0#u8

/-- Point answer `i`, or zeros past the end. -/
def pAt (a : Slice (Array U8 64#usize)) (i : ℕ) : Array U8 64#usize :=
  if h : i < a.length then a.val[i] else Array.repeat 64#usize 0#u8

/-- Pairing answer `i`, or `false` past the end. -/
def bAt (a : Slice Bool) (i : ℕ) : Bool :=
  if h : i < a.length then a.val[i] else false

/-- `hl'` is `hl` after the calls `C`, with `dd` more digests, `dp` more points and `db` more
pairing answers used. -/
def Step (hl hl' : HL) (C : List host_log.Call) (dd dp db : ℕ) : Prop :=
  hl'.bad = hl.bad ∧ hl'.public_inputs = hl.public_inputs ∧ hl'.answers = hl.answers ∧
    hl'.calls.val = hl.calls.val ++ C ∧ hl'.digests_used.val = hl.digests_used.val + dd ∧
    hl'.hints = hl.hints ∧ hl'.points_used.val = hl.points_used.val + dp ∧
    hl'.pairings_used.val = hl.pairings_used.val + db

/-- `hl` can log `n` more calls of each kind without an overflow. -/
def Room (hl : HL) (n : ℕ) : Prop :=
  hl.calls.val.length + n ≤ Usize.max ∧ hl.digests_used.val + n ≤ Usize.max ∧
    hl.points_used.val + n ≤ Usize.max ∧ hl.pairings_used.val + n ≤ Usize.max

theorem step_refl (hl : HL) : Step hl hl [] 0 0 0 := by
  simp [Step]

theorem step_trans {hl hl1 hl2 : HL} {C C' : List host_log.Call} {a b c a' b' c' : ℕ}
    (h1 : Step hl hl1 C a b c) (h2 : Step hl1 hl2 C' a' b' c') :
    Step hl hl2 (C ++ C') (a + a') (b + b') (c + c') := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := h2
  refine ⟨f1.trans e1, f2.trans e2, f3.trans e3, ?_, ?_, f6.trans e6, ?_, ?_⟩
  · rw [f4, e4, List.append_assoc]
  · omega
  · omega
  · omega

theorem room_step {hl hl' : HL} {C : List host_log.Call} {a b c n : ℕ} (hr : Room hl n)
    (hs : Step hl hl' C a b c) (hC : C.length ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hn : 1 ≤ n) : Room hl' (n - 1) := by
  obtain ⟨-, -, -, e4, e5, -, e7, e8⟩ := hs
  obtain ⟨r1, r2, r3, r4⟩ := hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e4, List.length_append]; omega
  · omega
  · omega
  · omega

theorem digest_at_spec (a : Slice (Array U8 32#usize)) (i : Usize) :
    host_log.digest_at a i ⦃ d => d = dAt a i.val ⦄ := by
  unfold host_log.digest_at
  by_cases h : i.val < a.length
  · simp only [show i < a.len by scalar_tac, ↓reduceIte]
    step as ⟨d, hd⟩
    simp only [dAt, h, ↓reduceDIte, hd]
  · simp only [show ¬ i < a.len by scalar_tac, ↓reduceIte, spec_ok]
    simp only [dAt, h, ↓reduceDIte]

theorem keccak_vec_spec (hl : HL) (data : alloc.vec.Vec U8) (hr : Room hl 1) :
    host_log.HostLog.keccak_vec hl data ⦃ d hl' =>
      d = dAt hl.answers.digests hl.digests_used.val ∧
      Step hl hl' [host_log.Call.Keccak data] 1 0 0 ⦄ := by
  obtain ⟨r1, r2, -, -⟩ := hr
  unfold host_log.HostLog.keccak_vec
  step with alloc.vec.Vec.push_spec hl.calls _ (by omega) as ⟨v, hv⟩
  step with digest_at_spec as ⟨d, hd⟩
  step as ⟨i, hi⟩
  exact ⟨hd, rfl, rfl, rfl, hv, by simp [hi], rfl, rfl, rfl⟩

theorem next_point_spec (hl : HL) (h : hl.points_used.val + 1 ≤ Usize.max) :
    host_log.HostLog.next_point hl ⦃ p hl' =>
      p = pAt hl.answers.points hl.points_used.val ∧ Step hl hl' [] 0 1 0 ⦄ := by
  unfold host_log.HostLog.next_point pAt
  step as ⟨i, hi⟩
  split
  · step as ⟨a, ha⟩
    refine ⟨?_, rfl, rfl, rfl, by simp, rfl, rfl, by simp [hi], rfl⟩
    simp only [show hl.points_used.val < hl.answers.points.length by scalar_tac, ↓reduceDIte, ha]
  · simp only [spec_ok]
    refine ⟨by simp only [show ¬ hl.points_used.val < hl.answers.points.length by scalar_tac,
      ↓reduceDIte], rfl, rfl, rfl, by simp, rfl, rfl, by simp [hi], rfl⟩

/-- A call that returns a point: it logs `c` and returns the next point. -/
theorem point_call_spec (hl : HL) (c : host_log.Call) (hr : Room hl 1) :
    (do
      let v ← alloc.vec.Vec.push hl.calls c
      host_log.HostLog.next_point { hl with calls := v }) ⦃ p hl' =>
      p = pAt hl.answers.points hl.points_used.val ∧ Step hl hl' [c] 0 1 0 ⦄ := by
  obtain ⟨r1, -, r3, -⟩ := hr
  step with alloc.vec.Vec.push_spec hl.calls _ (by omega) as ⟨v, hv⟩
  apply spec_mono (next_point_spec _ (by simpa using r3))
  rintro ⟨p, hl'⟩ ⟨hp, s1, s2, s3, s4, s5, s6, s7, s8⟩
  refine ⟨hp, s1, s2, s3, ?_, s5, s6, s7, s8⟩
  rw [s4]; simpa using hv

theorem mul_words_spec (hl : HL) (p : Array U8 64#usize) (s : Array U64 4#usize)
    (hr : Room hl 1) :
    host_log.HostLog.mul_words hl p s ⦃ q hl' =>
      q = pAt hl.answers.points hl.points_used.val ∧
      Step hl hl' [host_log.Call.G1Mul p s] 0 1 0 ⦄ := by
  unfold host_log.HostLog.mul_words
  exact point_call_spec hl _ hr

theorem add_points_spec (hl : HL) (a b : Array U8 64#usize) (hr : Room hl 1) :
    host_log.HostLog.add_points hl a b ⦃ q hl' =>
      q = pAt hl.answers.points hl.points_used.val ∧
      Step hl hl' [host_log.Call.G1Add a b] 0 1 0 ⦄ := by
  unfold host_log.HostLog.add_points
  exact point_call_spec hl _ hr

theorem pairing_points_spec (hl : HL) (a b : Array U8 64#usize) (hr : Room hl 1) :
    host_log.HostLog.pairing_points hl a b ⦃ e hl' =>
      e = bAt hl.answers.pairings hl.pairings_used.val ∧
      Step hl hl' [host_log.Call.PairingCheck a b] 0 0 1 ⦄ := by
  obtain ⟨r1, -, -, r4⟩ := hr
  unfold host_log.HostLog.pairing_points bAt
  step with alloc.vec.Vec.push_spec hl.calls _ (by omega) as ⟨v, hv⟩
  step as ⟨i, hi⟩
  split
  · step as ⟨b, hb⟩
    refine ⟨?_, rfl, rfl, rfl, hv, rfl, rfl, rfl, by simp [hi]⟩
    simp only [show hl.pairings_used.val < hl.answers.pairings.length by scalar_tac,
      ↓reduceDIte, hb]
  · simp only [spec_ok]
    exact ⟨by simp only [show ¬ hl.pairings_used.val < hl.answers.pairings.length by scalar_tac,
      ↓reduceDIte], rfl, rfl, rfl, hv, rfl, rfl, rfl, by simp [hi]⟩

end Fold
