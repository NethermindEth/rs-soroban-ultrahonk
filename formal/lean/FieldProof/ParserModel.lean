import FieldProof.ParserHost
/-! The model of a proof's checks that both parsers are proven against: after the pairing-point
object, a proof is a sequence of scalars and points, each checked as it is read, and a parser
returns the error of the first element that fails its check. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg)

abbrev PE := ultrahonk_core.proof.ProofError

/-- An element of a proof: a scalar (one word) or a point (two words). -/
inductive It | s | p

/-- Words of an element. -/
def It.w : It → ℕ
  | .s => 1
  | .p => 2

/-- Element `i` at word `o` passes its check. -/
def It.ok (bad : Slice (Array U8 64#usize)) (pf : List U8) (o : ℕ) : It → Prop
  | .s => numAt pf o < r
  | .p => Good bad (seg pf o 2)

/-- The error of an element that fails its check. -/
def It.err : It → PE
  | .s => .NonCanonicalField
  | .p => .InvalidPoint

/-- Words of a list of elements. -/
def W : List It → ℕ
  | [] => 0
  | i :: l => i.w + W l

open Classical in
/-- The error of the first element of `l`, read from word `o`, that fails its check. -/
noncomputable def firstErr (bad : Slice (Array U8 64#usize)) (pf : List U8) :
    List It → ℕ → Option PE
  | [], _ => none
  | i :: l, o => if i.ok bad pf o then firstErr bad pf l (o + i.w) else some i.err

/-- `l` when `zk`, nothing otherwise. -/
def opt (zk : Bool) (l : List It) : List It := if zk then l else []

/-- Words `o .. o + n` hold numbers below `r`. -/
def Canon (pf : List U8) (o n : ℕ) : Prop := ∀ k < n, numAt pf (o + k) < r

/-- The points at words `o + 2k`, `k < n`, are not in `bad`. -/
def Pts (bad : Slice (Array U8 64#usize)) (pf : List U8) (o n : ℕ) : Prop :=
  ∀ k < n, Good bad (seg pf (o + 2 * k) 2)

section
variable {bad : Slice (Array U8 64#usize)} {pf : List U8}

theorem W_append (l1 l2 : List It) : W (l1 ++ l2) = W l1 + W l2 := by
  induction l1 with
  | nil => simp [W]
  | cons i l ih => simp only [List.cons_append, W, ih]; omega

theorem W_rep (n : ℕ) (i : It) : W (List.replicate n i) = n * i.w := by
  induction n with
  | zero => simp [W]
  | succ n ih => simp only [List.replicate_succ, W, ih]; ring

theorem fe_none {l1 : List It} {o o' : ℕ} (l2 : List It) (h : firstErr bad pf l1 o = none)
    (hw : o' = o + W l1) : firstErr bad pf (l1 ++ l2) o = firstErr bad pf l2 o' := by
  subst hw
  induction l1 generalizing o with
  | nil => simp [W]
  | cons i l ih =>
    by_cases hi : i.ok bad pf o
    · simp only [firstErr, hi, ite_true] at h
      simp only [List.cons_append, firstErr, hi, ite_true, ih h, W]
      congr 1; omega
    · simp [firstErr, hi] at h

theorem fe_some {l1 : List It} {o : ℕ} {e : PE} (l2 : List It) (h : firstErr bad pf l1 o = some e) :
    firstErr bad pf (l1 ++ l2) o = some e := by
  induction l1 generalizing o with
  | nil => simp [firstErr] at h
  | cons i l ih =>
    by_cases hi : i.ok bad pf o
    · simp only [firstErr, hi, ite_true] at h
      simp only [List.cons_append, firstErr, hi, ite_true, ih h]
    · simp only [firstErr, hi, ite_false] at h
      simp only [List.cons_append, firstErr, hi, ite_false, h]

theorem fe_nil (o : ℕ) : firstErr bad pf [] o = none := rfl

theorem fe_s (o : ℕ) : firstErr bad pf [.s] o =
    if numAt pf o < r then none else some .NonCanonicalField := by
  by_cases h : numAt pf o < r <;> simp [firstErr, It.ok, It.err, h]

open Classical in
theorem fe_p (o : ℕ) : firstErr bad pf [.p] o =
    if Good bad (seg pf o 2) then none else some ultrahonk_core.proof.ProofError.InvalidPoint := by
  by_cases h : Good bad (seg pf o 2) <;> simp [firstErr, It.ok, It.err, h]

open Classical in
theorem fe_rep_s (n o : ℕ) : firstErr bad pf (List.replicate n .s) o =
    if Canon pf o n then none else some ultrahonk_core.proof.ProofError.NonCanonicalField := by
  induction n generalizing o with
  | zero => simp [firstErr, Canon]
  | succ n ih =>
    simp only [List.replicate_succ, firstErr, It.ok, It.err, It.w, ih]
    by_cases h0 : numAt pf o < r
    · by_cases hc : Canon pf (o + 1) n
      · have : Canon pf o (n + 1) := fun k hk => by
          rcases k with _ | k
          · simpa using h0
          · have := hc k (by omega); rwa [show o + (k + 1) = o + 1 + k by omega]
        simp [h0, hc, this]
      · have : ¬ Canon pf o (n + 1) := fun h => hc fun k hk => by
          have := h (k + 1) (by omega); rwa [show o + (k + 1) = o + 1 + k by omega] at this
        simp [h0, hc, this]
    · have : ¬ Canon pf o (n + 1) := fun h => h0 (by simpa using h 0 (by omega))
      simp [h0, this]

open Classical in
theorem fe_rep_p (n o : ℕ) : firstErr bad pf (List.replicate n .p) o =
    if Pts bad pf o n then none else some ultrahonk_core.proof.ProofError.InvalidPoint := by
  induction n generalizing o with
  | zero => simp [firstErr, Pts]
  | succ n ih =>
    simp only [List.replicate_succ, firstErr, It.ok, It.err, It.w, ih]
    by_cases h0 : Good bad (seg pf o 2)
    · by_cases hc : Pts bad pf (o + 2) n
      · have : Pts bad pf o (n + 1) := fun k hk => by
          rcases k with _ | k
          · simpa using h0
          · have := hc k (by omega); rwa [show o + 2 * (k + 1) = o + 2 + 2 * k by omega]
        simp [h0, hc, this]
      · have : ¬ Pts bad pf o (n + 1) := fun h => hc fun k hk => by
          have := h (k + 1) (by omega)
          rwa [show o + 2 * (k + 1) = o + 2 + 2 * k by omega] at this
        simp [h0, hc, this]
    · have : ¬ Pts bad pf o (n + 1) := fun h => h0 (by simpa using h 0 (by omega))
      simp [h0, this]

theorem fe_cons_ok {i : It} {o : ℕ} (l : List It) (h : i.ok bad pf o) :
    firstErr bad pf (i :: l) o = firstErr bad pf l (o + i.w) := by
  simp [firstErr, h]

theorem fe_cons_err {i : It} {o : ℕ} (l : List It) (h : ¬ i.ok bad pf o) :
    firstErr bad pf (i :: l) o = some i.err := by
  simp [firstErr, h]

theorem rep_s_none {n o : ℕ} (h : Canon pf o n) :
    firstErr bad pf (List.replicate n .s) o = none := by
  rw [fe_rep_s]; simp [h]

theorem rep_s_some {n o : ℕ} (l : List It) (h : ¬ Canon pf o n) :
    firstErr bad pf (List.replicate n .s ++ l) o = some .NonCanonicalField := by
  apply fe_some; rw [fe_rep_s]; simp [h]

theorem rep_p_none {n o : ℕ} (h : Pts bad pf o n) :
    firstErr bad pf (List.replicate n .p) o = none := by
  rw [fe_rep_p]; simp [h]

theorem rep_p_some {n o : ℕ} (l : List It) (h : ¬ Pts bad pf o n) :
    firstErr bad pf (List.replicate n .p ++ l) o = some .InvalidPoint := by
  apply fe_some; rw [fe_rep_p]; simp [h]

theorem Canon_add (o a b : ℕ) : Canon pf o (a + b) ↔ Canon pf o a ∧ Canon pf (o + a) b := by
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), fun k hk => by rw [Nat.add_assoc]; exact h (a + k) (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    by_cases hka : k < a
    · exact h1 k hka
    · have := h2 (k - a) (by omega); rwa [show o + a + (k - a) = o + k by omega] at this

end

theorem W_opt (zk : Bool) (l : List It) : W (opt zk l) = Tx.zb zk * W l := by
  cases zk <;> simp [opt, W, Tx.zb]

/-- One when `zk`, zero otherwise. -/
abbrev z (zk : Bool) : ℕ := Tx.zb zk

/-- Coefficients of a round univariate. -/
def cnt (zk : Bool) : ℕ := 8 + z zk

/-- The elements from the Gemini masking commitment to the Libra sum. -/
def LW (zk : Bool) : List It :=
  opt zk [.p] ++ (List.replicate 8 .p ++ (opt zk [.p] ++ opt zk [.s]))

/-- The elements from the sumcheck rounds to the last two Libra commitments. -/
def LS (zk : Bool) (n : ℕ) : List It :=
  List.replicate (n * cnt zk) .s ++
    (opt zk [.s] ++ (List.replicate 41 .s ++ (opt zk [.s] ++ (opt zk [.p] ++ opt zk [.p]))))

/-- The elements from the Gemini fold commitments to the KZG quotient. -/
def LO (zk : Bool) (n : ℕ) : List It :=
  List.replicate (n - 1) .p ++ (List.replicate n .s ++ (List.replicate (4 * z zk) .s ++ [.p, .p]))

/-- Words of the witness stage. -/
theorem W_LW (zk : Bool) : W (LW zk) = 16 + 5 * z zk := by
  cases zk <;> simp [LW, opt, W, It.w, Tx.zb]

theorem W_LS (zk : Bool) (n : ℕ) : W (LS zk n) = n * cnt zk + 41 + 6 * z zk := by
  cases zk <;> simp [LS, opt, W_append, W_rep, W, It.w, Tx.zb, cnt]

end Parser
