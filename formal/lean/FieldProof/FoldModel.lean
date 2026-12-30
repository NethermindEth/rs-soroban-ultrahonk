import FieldProof.FoldDefs
/-! Parts of the fold model that both specs build on: the limb bytes of the object, the five
calls before the pairing check, and the errors of `foldErr`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

open Parser (L8 lim Fit Good P0 P1 Z64 PE)

/-- The limbs of the values `x 0 .. x 7`, each as 32 big-endian bytes. -/
def LW (x : ℕ → ℕ) : L8 :=
  Array.from ((List.range 8).map fun k => Array.from (Tx.be32 (x k)) (by simp)) (by simp)

theorem lw_lim (x : ℕ → ℕ) (k : ℕ) (hk : k < 8) : (lim (LW x) k).val = Tx.be32 (x k) := by
  simp [lim, LW, Array.from_val, getElem!_pos, List.getElem_map, List.getElem_range, hk]

theorem lw_eq (W : L8) (x : ℕ → ℕ) (h : ∀ k < 8, (lim W k).val = Tx.be32 (x k)) :
    W = LW x :=
  Parser.L8_ext _ _ fun k hk => by rw [h k hk, lw_lim x k hk]

theorem lw_congr {x y : ℕ → ℕ} (h : ∀ k < 8, x k = y k) : LW x = LW y :=
  lw_eq _ _ fun k hk => by rw [lw_lim x k hk, h k hk]

theorem room_le {hl : HL} {m n : ℕ} (hr : Room hl n) (h : m ≤ n) : Room hl m := by
  obtain ⟨r1, r2, r3, r4⟩ := hr
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem room_after {hl hl' : HL} {C : List host_log.Call} {a b c n k : ℕ} (hr : Room hl n)
    (hs : Step hl hl' C a b c) (hC : C.length ≤ k) (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k)
    (hn : k ≤ n) : Room hl' (n - k) := by
  obtain ⟨-, -, -, e4, e5, -, e7, e8⟩ := hs
  obtain ⟨r1, r2, r3, r4⟩ := hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e4, List.length_append]; omega
  · omega
  · omega
  · omega

theorem step_ans {hl hl' : HL} {C : List host_log.Call} {a b c : ℕ} (s : Step hl hl' C a b c) :
    hl'.answers = hl.answers := s.2.2.1

theorem step_pts {hl hl' : HL} {C : List host_log.Call} {a b c : ℕ} (s : Step hl hl' C a b c) :
    hl'.points_used.val = hl.points_used.val + b := s.2.2.2.2.2.2.1

/-- `f` are the two sums of a fold from `hl`, and `hl'` is `hl` after the five calls before the
pairing check: the Keccak hash of the four points, `s * p0 + P0'` and `s * p1 + P1'`. -/
def Folded (hl : HL) (L : L8) (p0 p1 : Array U8 64#usize)
    (f : Array U8 64#usize × Array U8 64#usize) (hl' : HL) : Prop :=
  ∃ (D : alloc.vec.Vec U8) (s : Array U64 4#usize) (q0 q1 : Array U8 64#usize),
    f = (pAt hl.answers.points (hl.points_used.val + 1),
      pAt hl.answers.points (hl.points_used.val + 3)) ∧
    Step hl hl' [.Keccak D, .G1Mul p0 s, .G1Add (pAt hl.answers.points hl.points_used.val) q0,
      .G1Mul p1 s, .G1Add (pAt hl.answers.points (hl.points_used.val + 2)) q1] 1 4 0 ∧
    D.val = P0 L ++ P1 L ++ p0.val ++ p1.val ∧
    wsum s = Consistency.Core.beNum (dAt hl.answers.digests hl.digests_used.val) % r ∧
    q0.val = P0 L ∧ q1.val = P1 L

/-- A pairing check of the two sums completes the calls of `FoldCalls`. -/
theorem folded_post {hl hl1 hl2 : HL} {L : L8} {p0 p1 : Array U8 64#usize}
    {f : Array U8 64#usize × Array U8 64#usize} (h : Folded hl L p0 p1 f hl1)
    (s : Step hl1 hl2 [.PairingCheck f.1 f.2] 0 0 1) :
    bAt hl1.answers.pairings hl1.pairings_used.val =
      bAt hl.answers.pairings hl.pairings_used.val ∧
    ∃ C, FoldCalls hl L p0 p1 C ∧ Step hl hl2 C 1 4 1 := by
  obtain ⟨D, s', q0, q1, rfl, st, hD, hs, h0, h1⟩ := h
  refine ⟨by rw [st.2.2.1, st.2.2.2.2.2.2.2, Nat.add_zero], _,
    ⟨D, s', q0, q1, rfl, hD, hs, h0, h1⟩, ?_⟩
  simpa using step_trans st s

theorem foldErr_three {bad : Slice (Array U8 64#usize)} {L : L8} {e : PE}
    (h : foldErr bad L = some e) :
    e = .LimbOutOfRange ∨ e = .InvalidPoint ∨ e = .PointAtInfinity := by
  unfold foldErr at h
  split_ifs at h <;> simp_all

theorem foldErr_inf {bad : Slice (Array U8 64#usize)} {L : L8} (hF : Fit L)
    (g0 : Good bad (P0 L)) (g1 : Good bad (P1 L)) (h : P0 L = Z64 ∨ P1 L = Z64) :
    foldErr bad L = some .PointAtInfinity := by
  simp [foldErr, hF, g0, g1, h]

theorem foldErr_none {bad : Slice (Array U8 64#usize)} {L : L8} (hF : Fit L)
    (g0 : Good bad (P0 L)) (g1 : Good bad (P1 L)) (n0 : P0 L ≠ Z64) (n1 : P1 L ≠ Z64) :
    foldErr bad L = none := by
  simp [foldErr, hF, g0, g1, n0, n1]

/-- The error of a failed point read is the error of `foldErr`. -/
theorem foldErr_read {bad : Slice (Array U8 64#usize)} {L : L8} {e : PE}
    (h : (¬ Fit L ∧ e = .LimbOutOfRange) ∨ (Fit L ∧ ¬ Good bad (P0 L) ∧ e = .InvalidPoint) ∨
      (Fit L ∧ Good bad (P0 L) ∧ ¬ Good bad (P1 L) ∧ e = .InvalidPoint)) :
    foldErr bad L = some e := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, h3, rfl⟩ <;> simp [foldErr, *]

theorem foldPost_dflt {hl hl' : HL} {dflt : Prop} {L : L8} {p0 p1 : Array U8 64#usize}
    {o : Except PE Bool} (h : dflt) :
    FoldPost hl dflt L p0 p1 o hl' ↔ o = .ok (bAt hl.answers.pairings hl.pairings_used.val) ∧
      Step hl hl' [.PairingCheck p0 p1] 0 0 1 := by
  unfold FoldPost
  simp only [h, ↓reduceIte]

theorem foldPost_ndflt {hl hl' : HL} {dflt : Prop} {L : L8} {p0 p1 : Array U8 64#usize}
    {o : Except PE Bool} (h : ¬ dflt) :
    FoldPost hl dflt L p0 p1 o hl' ↔ match foldErr hl.bad L with
      | some e => o = .error e ∧ hl' = hl
      | none => o = .ok (bAt hl.answers.pairings hl.pairings_used.val) ∧
          ∃ C, FoldCalls hl L p0 p1 C ∧ Step hl hl' C 1 4 1 := by
  unfold FoldPost
  simp only [h, ↓reduceIte]
  exact Iff.rfl

end Fold
