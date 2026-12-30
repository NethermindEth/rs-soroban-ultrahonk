import FieldProof.TranscriptDefs
/-! Specs of `HostLog` as the transcript's `Keccak`: a hash appends a Keccak call
with its input to the log and returns the next digest. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {L0 : host_log.HostLog}

/-- `digest_at a i` is digest `i` of `a`. -/
theorem digest_at_spec (a : Slice (Array U8 32#usize)) (i : Usize) :
    host_log.digest_at a i ⦃ d => d = dig a i.val ⦄ := by
  unfold host_log.digest_at
  dsimp only
  split
  · step as ⟨x, hx⟩
    simp only [dig]
    rw [ite_eq_left (by scalar_tac), hx, getElem!_pos _ _ (by scalar_tac)]
  · simp only [spec_ok, dig]
    rw [ite_eq_right (by scalar_tac)]

/-- `keccak_vec` logs `Keccak data`, returns the digest of the count of digests used, and
counts one more. -/
theorem keccak_vec_spec (s : host_log.HostLog) (data : alloc.vec.Vec U8)
    (hc : s.calls.val.length < Usize.max) (hd : s.digests_used.val < Usize.max) :
    host_log.HostLog.keccak_vec s data ⦃ d s' =>
      d = dig s.answers.digests s.digests_used.val ∧
      s'.calls.val = s.calls.val ++ [host_log.Call.Keccak data] ∧
      s'.digests_used.val = s.digests_used.val + 1 ∧ Frame s s' ⦄ := by
  unfold host_log.HostLog.keccak_vec
  step with alloc.vec.Vec.push_spec s.calls _ hc as ⟨v, hv⟩
  step with digest_at_spec as ⟨d, hd'⟩
  step as ⟨i, hi⟩
  exact ⟨hd', hv, hi, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `extend_from_slice` appends the bytes of `x`. -/
theorem extend_spec (v : alloc.vec.Vec U8) (x : Slice U8) (h : v.val.length + x.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v x ⦃ v' => v'.val = v.val ++ x.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply spec_bind (List.clone_spec (fun _ _ => rfl))
  intro l hl
  simp [hl.1]

/-- `Frame` composes. -/
theorem Frame.trans {a b c : host_log.HostLog} (h1 : Frame a b) (h2 : Frame b c) : Frame a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h2
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6⟩

/-- `Frame` holds from a log to itself. -/
theorem Frame.refl (a : host_log.HostLog) : Frame a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Logging the input `v` of one more hash keeps `Rep`, with the record of that hash. -/
theorem rep_log (D : Slice (Array U8 32#usize)) (pi : Slice U8) (s s' : host_log.HostLog) (m : M)
    (hs : Rep D pi L0 s m) (v : alloc.vec.Vec U8) (x : List U8) (hvx : v.val = x)
    (hb : m.log.length + x.length ≤ pi.length + 2048 * (m.lens.length + 1))
    (hc : s'.calls.val = s.calls.val ++ [host_log.Call.Keccak v])
    (hd : s'.digests_used.val = s.digests_used.val + 1) (hf : Frame s s') :
    Rep D pi L0 s' (m.hash x) := by
  obtain ⟨hst, hfr, hdu, ⟨ins, hcalls, hflat, hlens⟩, hlb⟩ := hs
  refine ⟨hst, hfr.trans hf, by rw [hd, hdu]; simp [M.hash]; omega,
    ⟨ins ++ [v], ?_, ?_, ?_⟩, ?_⟩
  · rw [hc, hcalls]; simp [kcalls]
  · simp [M.hash, hflat, hvx]
  · simp [M.hash, hlens, hvx]
  · simp only [M.hash, List.length_append, List.length_singleton]; omega

/-- Under `Rep`, the counts of calls and digests leave room for one more hash. -/
theorem rep_room (D : Slice (Array U8 32#usize)) (pi : Slice U8) (s : host_log.HostLog) (m : M)
    (hs : Rep D pi L0 s m) (hk : m.lens.length < 64) :
    s.calls.val.length < Usize.max ∧ s.digests_used.val < Usize.max ∧
      dig s.answers.digests s.digests_used.val = dig D m.lens.length := by
  obtain ⟨⟨hD, -, -, hdm, hcm⟩, hfr, hdu, ⟨ins, hcalls, -, hlens⟩, -⟩ := hs
  have hl : ins.length = m.lens.length := by rw [← hlens, List.length_map]
  refine ⟨?_, by omega, ?_⟩
  · rw [hcalls]; simp [kcalls]; omega
  · rw [hfr.2.2.1, hdu, hD]

/-- A hash of `x` logs `x` and returns the digest of the call. -/
theorem hash_any (D : Slice (Array U8 32#usize)) (pi : Slice U8) (s : host_log.HostLog)
    (m : M) (hs : Rep D pi L0 s m) (x : Slice U8)
    (hb : m.log.length + x.length ≤ pi.length + 2048 * (m.lens.length + 1))
    (hk : m.lens.length < 64) :
    host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak.hash s x ⦃ d s' =>
      d = dig D m.lens.length ∧ Rep D pi L0 s' (m.hash x.val) ⦄ := by
  obtain ⟨hc, hd, hdig⟩ := rep_room D pi s m hs hk
  unfold host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak.hash
    host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64.keccak
  step with extend_spec (alloc.vec.Vec.new U8) x (by simp) as ⟨v, hv⟩
  apply spec_mono (keccak_vec_spec s v hc hd)
  rintro ⟨d, s'⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨by rw [h1, hdig], rep_log D pi s s' m hs v x.val (by simpa using hv) hb h2 h3 h4⟩

/-- The first hash logs the key hash, the public inputs and `tail`. -/
theorem hash_first_spec (D : Slice (Array U8 32#usize)) (pi : Slice U8)
    (s : host_log.HostLog) (m : M) (hs : Rep D pi L0 s m) (hm : m.log.length ≤ 2048 * m.lens.length)
    (vk : Array U8 32#usize) (x : Slice U8) (hx : x.length ≤ 2000) (hk : m.lens.length < 64) :
    host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak.hash_first s vk x ⦃ d s' =>
      d = dig D m.lens.length ∧ Rep D pi L0 s' (m.hash (vk.val ++ pi.val ++ x.val)) ⦄ := by
  obtain ⟨hc, hd, hdig⟩ := rep_room D pi s m hs hk
  have hpi : s.public_inputs = pi := by rw [hs.2.1.2.1, hs.1.2.1]
  have hpb : pi.length + 4096 ≤ Usize.max := hs.1.2.2.1
  unfold host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak.hash_first
  step as ⟨a, ha⟩
  have hav : a.val = vk.val := by rw [ha]; simp [Array.to_slice]
  have hal : a.length = 32 := by scalar_tac
  step with extend_spec (alloc.vec.Vec.new U8) a (by simp) as ⟨v, hv⟩
  step with extend_spec v s.public_inputs (by
    have : v.val.length = a.length := by rw [hv]; simp
    rw [hpi]; scalar_tac) as ⟨v1, hv1⟩
  step with extend_spec v1 x (by
    have : v1.val.length = a.length + s.public_inputs.length := by
      rw [hv1, hv]; simp only [List.length_append]; simp
    rw [hpi] at this; scalar_tac) as ⟨v2, hv2⟩
  apply spec_mono (keccak_vec_spec s v2 hc hd)
  rintro ⟨d, s'⟩ ⟨h1, h2, h3, h4⟩
  refine ⟨by rw [h1, hdig], rep_log D pi s s' m hs v2 _ (by rw [hv2, hv1, hv, hpi, hav]; simp)
    ?_ h2 h3 h4⟩
  have : x.val.length = x.length := rfl
  have : pi.val.length = pi.length := rfl
  simp only [List.length_append, Array.length]
  have : vk.val.length = 32 := by simp
  omega

/-- A `HostLog` answers from the digests its start log had left. -/
theorem host_sim (D : Slice (Array U8 32#usize)) (pi : Slice U8) (L0 : host_log.HostLog) :
    Sim D pi host_log.HostLog.Insts.Ultrahonk_coreTranscriptKeccak (Rep D pi L0) where
  small _ _ hs := hs.1.2.2.1
  hash s m hs x hx hk := hash_any D pi s m hs x (by have := hs.2.2.2.2; omega) hk
  long s m hs hm x hx hk := hash_any D pi s m hs x (by omega) hk
  first s m hs hm vk x hx hk := hash_first_spec D pi s m hs hm vk x hx hk

/-- A log with the same record as another, from the same start, has the same calls. -/
theorem ins_unique : ∀ (a b : List (alloc.vec.Vec U8)),
    (a.map (·.val)).flatten = (b.map (·.val)).flatten →
    a.map (·.val.length) = b.map (·.val.length) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: a, y :: b, h1, h2 => by
    simp only [List.map_cons, List.flatten_cons, List.cons.injEq] at h1 h2
    obtain ⟨hl, h2⟩ := h2
    obtain ⟨hxy, h1⟩ := List.append_inj h1 hl
    exact congrArg₂ List.cons ((alloc.vec.Vec.eq_iff x y).mpr hxy) (ins_unique a b h1 h2)

end Tx
