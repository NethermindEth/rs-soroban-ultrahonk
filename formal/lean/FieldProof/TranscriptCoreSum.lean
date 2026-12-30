import FieldProof.TranscriptCore
/-! Spec of the core's sumcheck rounds over any `Keccak` that answers from `D` (`Sim`): round `i` hashes the previous
challenge and univariate `i`, as `sumM` records. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

variable {κ : Type} {I : ultrahonk_core.transcript.Keccak κ} {R : κ → M → Prop}

open Sumcheck (F fv)
open Rel.Core (FV)

/-- The sumcheck challenges of the core: challenge `j` below `n` is challenge `k + j` since the
start log. -/
def SumInv (R : κ → M → Prop) (D : Slice (Array U8 32#usize)) (pf : List U8)
    (m : M) (o L : ℕ) (i : ℕ) (s : κ) (w : Slice U8) (prev : Array U32 9#usize)
    (ch : Array (Array U32 9#usize) 25#usize) : Prop :=
  R s (sumM D pf o L m i) ∧ w.val = pf.drop (32 * (o + L * i)) ∧
    FV prev (chal D (m.lens.length + i - 1) : F) ∧
    ∀ j < 25, FV (ch.val[j]!) (if j < i then (chal D (m.lens.length + j) : F) else 0)

theorem sum_loop (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (pf : List U8) (m : M)
    (o : ℕ) (L : Usize) (hL : L.val ≤ 9) (n : Usize) (hn : n.val ≤ 25)
    (hk : m.lens.length + n.val < 64)
    (hpf : 32 * (o + L.val * n.val) ≤ pf.length) (s : κ) (w : Slice U8)
    (prev : Array U32 9#usize) (ch : Array (Array U32 9#usize) 25#usize)
    (h0 : SumInv R D pf m o L.val 0 s w prev ch) :
    ultrahonk_core.transcript.generate_sumcheck_challenges_loop I s w prev n L ch 0#usize
      ⦃ s' w' prev' ch' => SumInv R D pf m o L.val n.val s' w' prev' ch' ⦄ := by
  unfold ultrahonk_core.transcript.generate_sumcheck_challenges_loop
  apply loop.spec_decr_nat (measure := fun st => 25 - st.2.2.2.2.val)
    (inv := fun st => st.2.2.2.2.val ≤ n.val ∧
      SumInv R D pf m o L.val st.2.2.2.2.val st.1 st.2.1 st.2.2.1 st.2.2.2.1)
  · rintro ⟨s1, w1, p1, c1, i⟩ ⟨hi, hs1, hw1, hp1, hc1⟩
    unfold ultrahonk_core.transcript.generate_sumcheck_challenges_loop.body
    simp only [cpl_eq]
    dsimp only at hi hs1 hw1 hp1 hc1 ⊢
    split
    · split
      · have hlen := sumM_length D pf o L.val m i.val
        step with take_at pf (o + L.val * i.val) w1 hw1 L (by
          have : L.val * i.val + L.val ≤ L.val * n.val := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by scalar_tac)
          omega) as ⟨x, w2, hx1, hx2, hx3⟩
        step with round_core D pi K s1 _ hs1 (by rw [hlen]; scalar_tac) p1
          (by rw [hlen]; exact hp1) x (by scalar_tac) as ⟨f, s2, hf, hs2⟩
        step with Rel.Core.clone_v f _ hf as ⟨f1, hf1⟩
        step as ⟨a, ha⟩
        step as ⟨i1, hi1⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hi1]; simp only [sumM]; rw [hx1] at hs2; exact hs2
        · rw [hx3, hi1]; congr 2; ring
        · rw [hi1, hlen] at *; simpa using hf
        · intro j hj
          rw [ha]
          by_cases hji : j = i.val
          · subst hji
            rw [get_set_eq _ _ _ (by scalar_tac), ite_eq_left (by scalar_tac)]
            rw [hlen] at hf1; exact hf1
          · rw [get_set_ne _ _ _ _ hji]
            have := hc1 j hj
            by_cases hj' : j < i.val
            · rw [ite_eq_left hj', ite_eq_left (by scalar_tac)] at *; assumption
            · rw [ite_eq_right hj', ite_eq_right (by scalar_tac)] at *; assumption
      · have : i.val = n.val := by scalar_tac
        simp only [spec_ok, uncurry']
        rw [← this]; exact ⟨hs1, hw1, hp1, hc1⟩
    · have : i.val = n.val := by scalar_tac
      simp only [spec_ok, uncurry']
      rw [← this]; exact ⟨hs1, hw1, hp1, hc1⟩
  · exact ⟨by simp, h0⟩

/-- The sumcheck rounds: `log_n` univariates of the flavour's length. -/
theorem sumcheck_core (D : Slice (Array U8 32#usize)) (pi : Slice U8) (K : Sim D pi I R) (s : κ)
    (m : M) (hs : R s m) (pf : List U8) (o : ℕ) (w : Slice U8)
    (hw : w.val = pf.drop (32 * o)) (prev : Array U32 9#usize)
    (hp : FV prev (chal D (m.lens.length - 1) : F)) (zk : Bool) (n : Usize) (hn : n.val ≤ 25)
    (hk : m.lens.length + n.val < 64) (hpf : 32 * (o + ulen zk * n.val) ≤ pf.length) :
    ultrahonk_core.transcript.generate_sumcheck_challenges I s zk w prev n ⦃ r s' w' =>
      SumInv R D pf m o (ulen zk) n.val s' w' r.2 r.1 ⦄ := by
  unfold ultrahonk_core.transcript.generate_sumcheck_challenges
  have hL : (if zk then ok ultrahonk_core.types.ZK_BATCHED_RELATION_PARTIAL_LENGTH
      else ok ultrahonk_core.types.BATCHED_RELATION_PARTIAL_LENGTH : Result Usize) =
      ok (if zk then 9#usize else 8#usize) := by
    cases zk <;> simp [ultrahonk_core.types.ZK_BATCHED_RELATION_PARTIAL_LENGTH,
      ultrahonk_core.types.BATCHED_RELATION_PARTIAL_LENGTH]
  have hLv : (if zk then 9#usize else 8#usize).val = ulen zk := by cases zk <;> rfl
  rw [hL]; simp only [bind_ok]
  step with zero_array_v as ⟨z, hz⟩
  step with sum_loop D pi K pf m o _ (by rw [hLv]; unfold ulen zb; split <;> omega) n hn hk
    (by rw [hLv]; exact hpf) s w prev z (by
      refine ⟨hs, by simpa using hw, by simpa using hp, fun j hj => ?_⟩
      simpa using hz j hj) as ⟨s', w', p', c', hinv⟩
  rw [hLv] at hinv
  exact hinv

/-- The challenges of `generate_transcript` that a proof of `n` rounds gives, as field
values. -/
def alphaV (D : Slice (Array U8 32#usize)) (i : ℕ) : F := (chal D 4 : F) ^ (i + 1)

def gateV (D : Slice (Array U8 32#usize)) (n j : ℕ) : F :=
  if j < n then (chal D 5 : F) ^ (2 ^ j) else 0

def uV (D : Slice (Array U8 32#usize)) (zk : Bool) (n j : ℕ) : F :=
  if j < n then (chal D (6 + zb zk + j) : F) else 0

/-- The core transcript `t` holds the model challenges. -/
def CoreT (D : Slice (Array U8 32#usize)) (zk : Bool) (n : ℕ) (t : ultrahonk_core.types.Transcript) :
    Prop :=
  FV t.rel_params.eta (chal D 0 : F) ∧ FV t.rel_params.rom_logup_gamma (chal D 1 : F) ∧
  FV t.rel_params.beta (chal D 2 : F) ∧ FV t.rel_params.gamma (chal D 3 : F) ∧
  FV t.rel_params.public_inputs_delta 0 ∧
  (∀ i < 30, FV (t.alphas.val[i]!) (alphaV D i)) ∧
  (∀ j < 25, FV (t.gate_challenges.val[j]!) (gateV D n j)) ∧
  (match t.libra_challenge with
    | none => zk = false
    | some l => zk = true ∧ FV l (chal D 6 : F)) ∧
  (∀ j < 25, FV (t.sumcheck_u_challenges.val[j]!) (uV D zk n j)) ∧
  FV t.rho (chal D (6 + zb zk + n) : F) ∧ FV t.gemini_r (chal D (7 + zb zk + n) : F) ∧
  FV t.shplonk_nu (chal D (8 + zb zk + n) : F) ∧ FV t.shplonk_z (chal D (9 + zb zk + n) : F)

/-- Proof words of the flavour and `n`: the model rounds and the KZG quotient. -/
def pwords (zk : Bool) (n : ℕ) : ℕ := h0 zk n + 4

end Tx
