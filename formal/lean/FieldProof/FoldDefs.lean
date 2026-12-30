import FieldProof.FoldWords
import FieldProof.FoldHost
import FieldProof.ClaimsParser
import FieldProof.VkHost
/-! The model both pairing folds are proven against: from a log `hl`, the limb words `L` of the
pairing-point object and the opening pair `p0`, `p1`, the calls the fold logs and its result. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Fold

open Parser (L8 lim Fit Good P0 P1 Z64 PE)

open Classical in
/-- The error of a pairing-point object that is not the default one, if any: a limb too wide, a
point the host rejects, or a point at infinity. -/
noncomputable def foldErr (bad : Slice (Array U8 64#usize)) (L : L8) : Option PE :=
  if ¬ Fit L then some .LimbOutOfRange
  else if ¬ Good bad (P0 L) then some .InvalidPoint
  else if ¬ Good bad (P1 L) then some .InvalidPoint
  else if P0 L = Z64 ∨ P1 L = Z64 then some .PointAtInfinity
  else none

/-- `C` are the calls of a fold from `hl`: the Keccak hash of the four points, then
`s * p0 + P0'` and `s * p1 + P1'` with `s` the digest modulo `r`, then the pairing check of the
two sums. Each point answer is the next one of the log. -/
def FoldCalls (hl : HL) (L : L8) (p0 p1 : Array U8 64#usize) (C : List host_log.Call) : Prop :=
  ∃ (D : alloc.vec.Vec U8) (s : Array U64 4#usize) (q0 q1 : Array U8 64#usize),
    C = [.Keccak D, .G1Mul p0 s, .G1Add (pAt hl.answers.points hl.points_used.val) q0,
      .G1Mul p1 s, .G1Add (pAt hl.answers.points (hl.points_used.val + 2)) q1,
      .PairingCheck (pAt hl.answers.points (hl.points_used.val + 1))
        (pAt hl.answers.points (hl.points_used.val + 3))] ∧
    D.val = P0 L ++ P1 L ++ p0.val ++ p1.val ∧
    wsum s = Consistency.Core.beNum (dAt hl.answers.digests hl.digests_used.val) % r ∧
    q0.val = P0 L ∧ q1.val = P1 L

/-- The calls of a fold are fixed by the log, the limbs and the pair. -/
theorem foldCalls_unique {hl : HL} {L : L8} {p0 p1 : Array U8 64#usize}
    {C C' : List host_log.Call} (h : FoldCalls hl L p0 p1 C) (h' : FoldCalls hl L p0 p1 C') :
    C = C' := by
  obtain ⟨D, s, q0, q1, rfl, hD, hs, h0, h1⟩ := h
  obtain ⟨D', s', q0', q1', rfl, hD', hs', h0', h1'⟩ := h'
  have eD : D = D' := alloc.vec.Vec.ext _ _ (hD.trans hD'.symm)
  have es : s = s' := words_ext s s' (hs.trans hs'.symm)
  have e0 : q0 = q0' := Aeneas.Std.Array.ext _ _ (h0.trans h0'.symm)
  have e1 : q1 = q1' := Aeneas.Std.Array.ext _ _ (h1.trans h1'.symm)
  subst eD es e0 e1
  rfl

open Classical in
/-- What a fold from `hl` does. With the default object (`dflt`), one pairing check of `p0`
and `p1`. Otherwise the error of `foldErr` with no call, or the calls of `FoldCalls`. The
result is the error or the pairing answer. -/
noncomputable def FoldPost (hl : HL) (dflt : Prop) (L : L8) (p0 p1 : Array U8 64#usize)
    (o : Except PE Bool) (hl' : HL) : Prop :=
  if dflt then
    o = .ok (bAt hl.answers.pairings hl.pairings_used.val) ∧
      Step hl hl' [.PairingCheck p0 p1] 0 0 1
  else
    match foldErr hl.bad L with
    | some e => o = .error e ∧ hl' = hl
    | none => o = .ok (bAt hl.answers.pairings hl.pairings_used.val) ∧
        ∃ C, FoldCalls hl L p0 p1 C ∧ Step hl hl' C 1 4 1

/-- Two folds with the same model, from logs that differ at most in their hints, end with the
same result, and each appends the same calls with the same counts. -/
theorem foldPost_unique {l1 l2 : HL} (hl : Vk.SameLog l1 l2) {dflt : Prop} {L : L8}
    {p0 p1 : Array U8 64#usize} {o o' : Except PE Bool} {h1 h2 : HL}
    (a : FoldPost l1 dflt L p0 p1 o h1) (b : FoldPost l2 dflt L p0 p1 o' h2) :
    o = o' ∧ ∃ C x y z, Step l1 h1 C x y z ∧ Step l2 h2 C x y z := by
  unfold Vk.SameLog at hl
  generalize l2.hints = H at hl
  subst hl
  unfold FoldPost at a b
  by_cases hd : dflt
  · simp only [hd, ↓reduceIte] at a b
    exact ⟨a.1.trans b.1.symm, _, _, _, _, a.2, b.2⟩
  · simp only [hd, ↓reduceIte] at a b
    cases hE : foldErr l1.bad L with
    | some e =>
      rw [hE] at a b
      obtain ⟨ao, rfl⟩ := a
      obtain ⟨bo, rfl⟩ := b
      exact ⟨ao.trans bo.symm, _, _, _, _, step_refl _, step_refl _⟩
    | none =>
      rw [hE] at a b
      obtain ⟨ao, C, hC, s1⟩ := a
      obtain ⟨bo, C', hC', s2⟩ := b
      rw [foldCalls_unique hC hC'] at s1
      exact ⟨ao.trans bo.symm, _, _, _, _, s1, s2⟩

/-- The same calls with the same counts keep two logs equal but for their hints. -/
theorem step_same {l1 l2 a b : HL} {C : List host_log.Call} {x y z : ℕ} (hl : Vk.SameLog l1 l2)
    (ha : Step l1 a C x y z) (hb : Step l2 b C x y z) : Vk.SameLog a b := by
  unfold Vk.SameLog at hl
  generalize l2.hints = H at hl
  subst hl
  obtain ⟨a1, a2, a3, a4, a5, -, a7, a8⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, -, b7, b8⟩ := hb
  obtain ⟨⟩ := a
  obtain ⟨⟩ := b
  simp only at a1 a2 a3 a4 a5 a7 a8 b1 b2 b3 b4 b5 b7 b8
  simp only [Vk.SameLog, host_log.HostLog.mk.injEq, true_and]
  exact ⟨b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm,
    alloc.vec.Vec.ext _ _ (b4.trans a4.symm), UScalar.eq_of_val_eq (b5.trans a5.symm),
    UScalar.eq_of_val_eq (b7.trans a7.symm), UScalar.eq_of_val_eq (b8.trans a8.symm)⟩

end Fold
