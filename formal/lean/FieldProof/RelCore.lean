import FieldProof.RelCoreOps
/-! What each function of `ultrahonk_core::relations` computes: its part of develop's batched
sum `devSum`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel.Core
open Sumcheck Sumcheck.Round

theorem FV.of_eq {c : A9} {x y : F} (h : FV c x) (e : x = y) : FV c y := e ▸ h

/-- Closes the final `FV` goal of a relation: reads the wire positions, then `ring`. -/
macro "close_fv" : tactic => `(tactic| (
  apply FV.of_eq (by assumption)
  simp only [widx, UScalar.ofNat, UScalar.ofNatCore_val_eq, Nat.reduceSub, arith6, arith7,
    permNum, permDen, perm0, perm1, perm2, tableTerm, lookupTerm, lookup3, lookup4, lookup5,
    rangeCheck, xAdd, yAdd, xDouble, yDouble, ell12, ell13, prc, omid, imono, ngat, mem14,
    mem15, mem16, mem17, mem18, mem19, rom20, rom21, nnf22, extV, ext, intSum, int,
    ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd] <;> ring))

/-- The core relation parameters, field by field. -/
def RPV (rp : ultrahonk_core.types.RelationParameters) (R : Params) : Prop :=
  FV rp.eta R.eta ∧ FV rp.rom_logup_gamma R.rlg ∧ FV rp.beta R.beta ∧ FV rp.gamma R.gamma ∧
    FV rp.public_inputs_delta R.pid

/-- An in-bounds read of an array of `Fr`. -/
@[step] theorem idx_v {n : Usize} (a : Array A9 n) (Y : ℕ → F) (ha : AV a Y) (i : Usize)
    (hi : i.val < n.val) : Array.index_usize a i ⦃ x => FV x (Y i.val) ⦄ := by
  rw [index_ok' a i hi]; simp only [spec_ok]; exact ha _ hi

@[step] theorem perm_factor_v (a b c : A9) (x y z : F) (ha : FV a x) (hb : FV b y)
    (hc : FV c z) :
    ultrahonk_core.relations.permutation_factor a b c ⦃ s => SV s (x * y + z) ⦄ := by
  unfold ultrahonk_core.relations.permutation_factor
  step*

instance : Inhabited ultrahonk_core.types.Wire := ⟨.Sigma1⟩

/-- An in-bounds read of a literal array. -/
theorem index_make {α : Type} [Inhabited α] {n : Usize} (l : List α) (h : l.length = n.val)
    (i : Usize) (hi : i.val < n.val) :
    Array.index_usize (Array.make n l h) i = ok (l[i.val]!) := by
  rw [index_ok' _ i hi]; simp

@[step] theorem grand_product_v (p : Array A9 41#usize) (P : ℕ → F) (hp : AV p P) (b : A9)
    (β : F) (hb : FV b β) (w0 w1 w2 w3 : A9) (x0 x1 x2 x3 : F) (h0 : FV w0 x0)
    (h1 : FV w1 x1) (h2 : FV w2 x2) (h3 : FV w3 x3) (c0 c1 c2 c3 : ultrahonk_core.types.Wire) :
    ultrahonk_core.relations.grand_product p b (Array.make 4#usize [w0, w1, w2, w3])
      (Array.make 4#usize [c0, c1, c2, c3]) ⦃ c => FV c (
      (P (widx c0) * β + x0) * (P (widx c1) * β + x1)
        * ((P (widx c2) * β + x2) * (P (widx c3) * β + x3))) ⦄ := by
  unfold ultrahonk_core.relations.grand_product
  simp (disch := scalar_tac) only [index_make]
  simp only [UScalar.ofNatCore_val_eq, List.getElem!_cons_zero, List.getElem!_cons_succ]
  step*

@[step] theorem range_check_v (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.relations.range_check a b ⦃ c => FV c (rangeCheck (y - x)) ⦄ := by
  unfold ultrahonk_core.relations.range_check
  step*
  apply FV.of_eq (by assumption)
  simp only [rangeCheck]; ring

@[step] theorem sbox_v (p : Array A9 41#usize) (P : ℕ → F) (hp : AV p P)
    (w c : ultrahonk_core.types.Wire) :
    ultrahonk_core.relations.sbox p w c ⦃ x => FV x (sb (P (widx w) + P (widx c))) ⦄ := by
  unfold ultrahonk_core.relations.sbox
  step*
  apply FV.of_eq (by assumption)
  simp [sb]

@[step] theorem core_arith_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) :
    ultrahonk_core.relations.arithmetic_relation p al ⦃ c =>
      FV c (A 5 * arith6 P + A 6 * arith7 P) ⦄ := by
  unfold ultrahonk_core.relations.arithmetic_relation
  have h1 := one_v
  step*
  close_fv

@[step] theorem core_perm_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) (rp : ultrahonk_core.types.RelationParameters) (R : Params)
    (hrp : RPV rp R) :
    ultrahonk_core.relations.permutation_relation p rp al ⦃ c =>
      FV c (perm0 P R + A 0 * perm1 P + A 1 * perm2 P) ⦄ := by
  unfold ultrahonk_core.relations.permutation_relation
  obtain ⟨_, _, _, _, _⟩ := hrp
  step*
  close_fv

@[step] theorem core_lookup_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) (rp : ultrahonk_core.types.RelationParameters) (R : Params)
    (hrp : RPV rp R) :
    ultrahonk_core.relations.lookup_relation p rp al ⦃ r =>
      FV r.1 (A 2 * lookup3 P R + A 4 * lookup5 P) ∧ FV r.2 (lookup4 P R) ⦄ := by
  unfold ultrahonk_core.relations.lookup_relation
  obtain ⟨_, _, _, _, _⟩ := hrp
  have h1 := one_v
  step*
  constructor
  · close_fv
  · close_fv

@[step] theorem core_range_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) :
    ultrahonk_core.relations.delta_range_relation p al ⦃ c =>
      FV c (A 7 * rangeCheck (P 29 - P 28) + A 8 * rangeCheck (P 30 - P 29)
        + A 9 * rangeCheck (P 31 - P 30) + A 10 * rangeCheck (P 36 - P 31)) ⦄ := by
  unfold ultrahonk_core.relations.delta_range_relation
  step*
  apply FV.of_eq (by assumption)
  simp only [widx, Nat.reduceSub]
  ring

@[step] theorem core_ell_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) :
    ultrahonk_core.relations.elliptic_relation p al ⦃ c =>
      FV c (A 11 * ell12 P + A 12 * ell13 P) ⦄ := by
  unfold ultrahonk_core.relations.elliptic_relation
  have h1 := one_v
  step*
  close_fv

/-- `eta`, `eta^2` and `eta^3`. -/
def EtaV (eta : Array A9 3#usize) (e : F) : Prop := AV eta (fun k => e ^ (k + 1))

@[step] theorem core_mem_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) (eta : Array A9 3#usize) (e : F) (he : EtaV eta e) :
    ultrahonk_core.relations.memory_relation p eta al ⦃ c =>
      FV c (A 13 * mem14 P e + A 14 * mem15 P + A 15 * mem16 P + A 16 * mem17 P e
        + A 17 * mem18 P + A 18 * mem19 P e) ⦄ := by
  unfold ultrahonk_core.relations.memory_relation
  unfold EtaV at he
  have h1 := one_v
  step*
  close_fv

@[step] theorem core_rom_spec (p : Array A9 41#usize) (P : ℕ → F) (hp : AV p P)
    (rp : ultrahonk_core.types.RelationParameters) (R : Params) (hrp : RPV rp R)
    (eta : Array A9 3#usize) (he : EtaV eta R.eta) :
    ultrahonk_core.relations.rom_logup_relation p rp eta ⦃ r =>
      FV r.1 (rom20 P R) ∧ FV r.2 (rom21 P) ⦄ := by
  unfold ultrahonk_core.relations.rom_logup_relation
  unfold EtaV at he
  obtain ⟨_, _, _, _, _⟩ := hrp
  have h1 := one_v
  step*
  constructor
  · close_fv
  · close_fv

@[step] theorem core_nnf_spec (p : Array A9 41#usize) (P : ℕ → F) (hp : AV p P) :
    ultrahonk_core.relations.nnf_relation p ⦃ c => FV c (nnf22 P) ⦄ := by
  unfold ultrahonk_core.relations.nnf_relation
  step*
  close_fv

@[step] theorem core_ext_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) :
    ultrahonk_core.relations.poseidon_external_relation p al ⦃ c =>
      FV c (A 22 * ext P 0 + A 23 * ext P 1 + A 24 * ext P 2 + A 25 * ext P 3) ⦄ := by
  unfold ultrahonk_core.relations.poseidon_external_relation
  step*
  close_fv

@[step] theorem core_int_spec (p : Array A9 41#usize) (al : Array A9 30#usize) (P A : ℕ → F)
    (hp : AV p P) (ha : AV al A) :
    ultrahonk_core.relations.poseidon_internal_relation p al ⦃ c =>
      FV c (A 26 * int P 0 + A 27 * int P 1 + A 28 * int P 2 + A 29 * int P 3) ⦄ := by
  unfold ultrahonk_core.relations.poseidon_internal_relation
  step*
  close_fv

/-- The core relation evaluation is develop's batched sum. -/
theorem core_spec (p : Array A9 41#usize) (rp : ultrahonk_core.types.RelationParameters)
    (al : Array A9 30#usize) (pw : A9) (P : ℕ → F) (R : Params) (A : ℕ → F) (D : F)
    (hp : AV p P) (hrp : RPV rp R) (ha : AV al A) (hd : FV pw D) :
    ultrahonk_core.relations.accumulate_relation_evaluations p rp al pw ⦃ c =>
      FV c (devSum P R A D) ⦄ := by
  unfold ultrahonk_core.relations.accumulate_relation_evaluations
  have hrp' := hrp
  obtain ⟨he, _, _, _, _⟩ := hrp'
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  step as ⟨e1, he1⟩
  have hE : EtaV (Array.make 3#usize [e1, e2, e3]) R.eta := by
    intro k hk; simp at hk
    interval_cases k
    · simpa using he1
    · simpa [pow_two] using he2
    · simpa [pow_succ, pow_two] using he3
  step*
  apply FV.of_eq (by assumption)
  simp only [devSum, Finset.sum_range_succ, Finset.sum_range_zero, slot, widx, Nat.reduceSub,
    Nat.reduceAdd]
  ring

end Rel.Core
