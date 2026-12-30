import FieldProof.RelRefBase
/-! What each function of `src/reference_relations.rs` computes: develop's subrelations. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Rel
open Sumcheck
open Claims (U4)

/-- Subrelations as reference values. -/
abbrev Evals := Array U4 31#usize

/-- `ev` holds `f k` at every slot `k` of `T`, and `evals` everywhere else. -/
def Upd (evals ev : Evals) (T : List ℕ) (f : ℕ → F) : Prop :=
  (∀ k, k ∉ T → ev.val[k]! = evals.val[k]!) ∧ ∀ k ∈ T, RV (ev.val[k]!) (f k)

theorem upd_nil (evals : Evals) (f : ℕ → F) : Upd evals evals [] f :=
  ⟨fun _ _ => rfl, fun _ h => absurd h (List.not_mem_nil)⟩

/-- Writing slot `i` extends an update by `i`. -/
theorem upd_set {evals ev : Evals} {T : List ℕ} {f : ℕ → F} (h : Upd evals ev T f)
    (i : Usize) (hi : i.val < 31) {x : U4} (hx : RV x (f i.val)) :
    Upd evals (ev.set i x) (i.val :: T) f := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [List.mem_cons, not_or] at hk
    rw [get_set_ne _ _ _ _ hk.1]; exact h.1 k hk.2
  · by_cases e : k = i.val
    · subst e; rw [get_set_eq _ _ _ (by simpa using hi)]; exact hx
    · rw [get_set_ne _ _ _ _ e]
      exact h.2 k (by simpa [e] using hk)

theorem RV.of_eq {x : U4} {a b : F} (h : RV x a) (e : a = b) : RV x b := e ▸ h

/-- `upd_set` with the value equation first, for `close_upd`. -/
theorem upd_set_eq {evals ev : Evals} {T : List ℕ} {f : ℕ → F} {x : U4} {a : F}
    (hx : RV x a) (i : Usize) (hi : i.val < 31) (e : a = f i.val) (h : Upd evals ev T f) :
    Upd evals (ev.set i x) (i.val :: T) f := upd_set h i hi (e ▸ hx)

/-- Closes `Upd evals (… .set i x) T f` goals built by `step*`, one slot at a time. -/
macro "close_upd" : tactic => `(tactic| (
  subst_vars
  repeat (first
    | exact upd_nil _ _
    | refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
      · simp only [slot, UScalar.ofNat, UScalar.ofNatCore_val_eq,
          reference_relations.accumulate_elliptic_relation.B_NEG, arith6, arith7, permNum,
          permDen, perm0, perm1, perm2, tableTerm, lookupTerm, lookup3, lookup4, lookup5,
          rangeCheck, xAdd, yAdd, xDouble, yDouble, ell12, ell13, prc, omid, imono, ngat,
          mem14, mem15, mem16, mem17, mem18, mem19, rom20, rom21, LS, SL, nnf22, sb, extV, ext,
          intSum, int]
        <;> (try push_cast) <;> ring)))

/-- An in-bounds read of an array of reference values. -/
theorem index_ok {n : Usize} (p : Array U4 n) (i : Usize) (h : i.val < n.val) :
    Array.index_usize p i = ok (p.val[i.val]!) := by
  have hl : i.val < p.val.length := by simpa using h
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hl,
    getElem!_pos p.val i.val hl]

/-- Replaces each read of `p` at a position of `reference_relations::wire` with its value. -/
macro "read_wires" : tactic => `(tactic| simp (disch := scalar_tac) only [
    reference_relations.wire.SIGMA1,
    reference_relations.wire.SIGMA2,
    reference_relations.wire.SIGMA3,
    reference_relations.wire.SIGMA4,
    reference_relations.wire.ID1,
    reference_relations.wire.ID2,
    reference_relations.wire.ID3,
    reference_relations.wire.ID4,
    reference_relations.wire.LAGRANGE_FIRST,
    reference_relations.wire.LAGRANGE_LAST,
    reference_relations.wire.Q_LOOKUP,
    reference_relations.wire.TABLE1,
    reference_relations.wire.TABLE2,
    reference_relations.wire.TABLE3,
    reference_relations.wire.TABLE4,
    reference_relations.wire.QM,
    reference_relations.wire.QR,
    reference_relations.wire.QO,
    reference_relations.wire.QC,
    reference_relations.wire.QL,
    reference_relations.wire.Q4,
    reference_relations.wire.Q_ARITH,
    reference_relations.wire.Q_RANGE,
    reference_relations.wire.Q_ELLIPTIC,
    reference_relations.wire.Q_MEMORY,
    reference_relations.wire.Q_NNF,
    reference_relations.wire.Q_POSEIDON2_EXTERNAL,
    reference_relations.wire.Q_POSEIDON2_INTERNAL,
    reference_relations.wire.WL,
    reference_relations.wire.WR,
    reference_relations.wire.WO,
    reference_relations.wire.W4,
    reference_relations.wire.Z_PERM,
    reference_relations.wire.LOOKUP_INVERSES,
    reference_relations.wire.LOOKUP_READ_COUNTS,
    reference_relations.wire.LOOKUP_READ_TAGS,
    reference_relations.wire.WL_SHIFT,
    reference_relations.wire.WR_SHIFT,
    reference_relations.wire.WO_SHIFT,
    reference_relations.wire.W4_SHIFT,
    reference_relations.wire.Z_PERM_SHIFT,
    index_ok, bind_tc_ok, UScalar.ofNat, UScalar.ofNatCore_val_eq])

/-- Every entity of `p` as a hypothesis, for `step*` to match. -/
macro "all_wires" hp:ident : tactic => `(tactic| (
  have := $hp 0 (by decide)
  have := $hp 1 (by decide)
  have := $hp 2 (by decide)
  have := $hp 3 (by decide)
  have := $hp 4 (by decide)
  have := $hp 5 (by decide)
  have := $hp 6 (by decide)
  have := $hp 7 (by decide)
  have := $hp 8 (by decide)
  have := $hp 9 (by decide)
  have := $hp 10 (by decide)
  have := $hp 11 (by decide)
  have := $hp 12 (by decide)
  have := $hp 13 (by decide)
  have := $hp 14 (by decide)
  have := $hp 15 (by decide)
  have := $hp 16 (by decide)
  have := $hp 17 (by decide)
  have := $hp 18 (by decide)
  have := $hp 19 (by decide)
  have := $hp 20 (by decide)
  have := $hp 21 (by decide)
  have := $hp 22 (by decide)
  have := $hp 23 (by decide)
  have := $hp 24 (by decide)
  have := $hp 25 (by decide)
  have := $hp 26 (by decide)
  have := $hp 27 (by decide)
  have := $hp 28 (by decide)
  have := $hp 29 (by decide)
  have := $hp 30 (by decide)
  have := $hp 31 (by decide)
  have := $hp 32 (by decide)
  have := $hp 33 (by decide)
  have := $hp 34 (by decide)
  have := $hp 35 (by decide)
  have := $hp 36 (by decide)
  have := $hp 37 (by decide)
  have := $hp 38 (by decide)
  have := $hp 39 (by decide)
  have := $hp 40 (by decide)))

/-- develop's `1 << 68`, as `src/reference_relations.rs` builds it. -/
@[step] theorem zr_limb_size :
    crypto_bigint.uint.Uint.from_words (Array.make 4#usize [0#u64, 16#u64, 0#u64, 0#u64])
      ⦃ z => RV z (2 ^ 68 : ℕ) ⦄ :=
  from_words_rv _ _ _ _ (2 ^ 68) (by simp) (by unfold r; norm_num)

/-- The reference relation parameters, field by field. -/
def PV (rp : reference_relations.RelationParameters) (R : Params) : Prop :=
  RV rp.eta R.eta ∧ RV rp.rom_logup_gamma R.rlg ∧ RV rp.beta R.beta ∧ RV rp.gamma R.gamma ∧
    RV rp.public_inputs_delta R.pid

@[step] theorem zr_pow (a : U4) (x : F) (ha : RV a x) (e : U64) :
    reference_relations.Zr.pow a e ⦃ z => RV z (x ^ e.val) ⦄ := by
  unfold reference_relations.Zr.pow reference_relations.Zr.pow_loop
  step as ⟨o, ho⟩
  apply loop.spec_decr_nat (measure := fun s => e.val - s.2.2.val)
    (inv := fun s => s.1 = a ∧ s.2.2.val ≤ e.val ∧ RV s.2.1 (x ^ s.2.2.val))
  · rintro ⟨b, acc, i⟩ ⟨hb, hi, hacc⟩
    unfold reference_relations.Zr.pow_loop.body
    dsimp only at hb hi hacc ⊢
    subst hb
    split
    · step with mul_rv acc b _ _ hacc ha as ⟨u, hu⟩
      step as ⟨i1, hi1⟩
      have hlt : i.val < e.val := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hi1, pow_succ]; exact hu
    · have : i.val = e.val := by scalar_tac
      simp only [spec_ok]; rwa [this] at hacc
  · exact ⟨rfl, by simp, by simpa using ho⟩

@[step] theorem zr_diag :
    reference_relations.Zr.internal_matrix_diagonal ⦃ d =>
      ∀ k < 4, RV (d.val[k]!) (DG k) ⦄ := by
  unfold reference_relations.Zr.internal_matrix_diagonal
  apply spec_bind (from_words_rv _ _ _ _ (DGn 0) (by simp [DGn]) (by unfold r DGn; norm_num))
  intro u hu
  apply spec_bind (from_words_rv _ _ _ _ (DGn 1) (by simp [DGn]) (by unfold r DGn; norm_num))
  intro u1 hu1
  apply spec_bind (from_words_rv _ _ _ _ (DGn 2) (by simp [DGn]) (by unfold r DGn; norm_num))
  intro u2 hu2
  apply spec_bind (from_words_rv _ _ _ _ (DGn 3) (by simp [DGn]) (by unfold r DGn; norm_num))
  intro u3 hu3
  simp only [spec_ok]
  intro k hk
  interval_cases k <;> simpa [DG] using ‹_›

/-- The reference evaluations, entity by entity. -/
def Ins (p : Array U4 41#usize) (P : ℕ → F) : Prop := ∀ k < 41, RV (p.val[k]!) (P k)

theorem ref_arith_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (rp : Params) :
    reference_relations.accumulate_arithmetic_relation p evals d ⦃ ev =>
      Upd evals ev [7, 6] (slot P rp D) ⦄ := by
  unfold reference_relations.accumulate_arithmetic_relation
  unfold Ins at hp
  read_wires
  have h15 := hp 15 (by decide)
  have h16 := hp 16 (by decide)
  have h17 := hp 17 (by decide)
  have h18 := hp 18 (by decide)
  have h19 := hp 19 (by decide)
  have h20 := hp 20 (by decide)
  have h21 := hp 21 (by decide)
  have h28 := hp 28 (by decide)
  have h29 := hp 29 (by decide)
  have h30 := hp 30 (by decide)
  have h31 := hp 31 (by decide)
  have h36 := hp 36 (by decide)
  have h39 := hp 39 (by decide)
  step*
  close_upd

theorem ref_perm_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)
    (rp : reference_relations.RelationParameters) (hrp : PV rp R) :
    reference_relations.accumulate_permutation_relation p rp evals d ⦃ ev =>
      Upd evals ev [2, 1, 0] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_permutation_relation
  unfold Ins at hp
  obtain ⟨_, _, _, _, _⟩ := hrp
  read_wires
  all_wires hp
  step*
  close_upd

theorem ref_lookup_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)
    (rp : reference_relations.RelationParameters) (hrp : PV rp R) :
    reference_relations.accumulate_log_derivative_lookup_relation p rp evals d ⦃ ev =>
      Upd evals ev [5, 4, 3] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_log_derivative_lookup_relation
  unfold Ins at hp
  obtain ⟨_, _, _, _, _⟩ := hrp
  read_wires
  all_wires hp
  step*
  close_upd

theorem ref_ell_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)  :
    reference_relations.accumulate_elliptic_relation p evals d ⦃ ev =>
      Upd evals ev [13, 12] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_elliptic_relation
  unfold Ins at hp
  read_wires
  all_wires hp
  step*
  close_upd

set_option maxHeartbeats 2000000 in
theorem ref_mem_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)
    (rp : reference_relations.RelationParameters) (hrp : PV rp R) :
    reference_relations.accumulate_memory_relation p rp evals d ⦃ ev =>
      Upd evals ev [14, 19, 18, 17, 16, 15] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_memory_relation
  unfold Ins at hp
  obtain ⟨_, _, _, _, _⟩ := hrp
  read_wires
  all_wires hp
  step*
  subst_vars
  refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
  · simp only [slot, UScalar.ofNatCore_val_eq, mem14, prc, omid]
  refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
  · simp only [slot, UScalar.ofNatCore_val_eq, mem19, ngat]
  refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
  · simp only [slot, UScalar.ofNatCore_val_eq, mem18, imono]
  refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
  · simp only [slot, UScalar.ofNatCore_val_eq, mem17, omid, ngat]
  refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
  · simp only [slot, UScalar.ofNatCore_val_eq, mem16, imono]
  refine upd_set_eq (by assumption) _ (by decide) ?_ ?_
  · simp only [slot, UScalar.ofNatCore_val_eq, mem15, omid]
  exact upd_nil _ _

theorem ref_rom_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)
    (rp : reference_relations.RelationParameters) (hrp : PV rp R) :
    reference_relations.accumulate_rom_logup_relation p rp evals d ⦃ ev =>
      Upd evals ev [21, 20] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_rom_logup_relation
  unfold Ins at hp
  obtain ⟨_, _, _, _, _⟩ := hrp
  read_wires
  all_wires hp
  step*
  close_upd

theorem ref_nnf_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)  :
    reference_relations.accumulate_nnf_relation p evals d ⦃ ev =>
      Upd evals ev [22] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_nnf_relation
  unfold Ins at hp
  read_wires
  all_wires hp
  step*
  have hi : i.val = 16384 := by
    have := congrArg BitVec.toNat i_post1
    simpa using this
  simp only [hi] at *
  close_upd

set_option maxHeartbeats 2000000 in
theorem ref_ext_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params)  :
    reference_relations.accumulate_poseidon_external_relation p evals d ⦃ ev =>
      Upd evals ev [26, 25, 24, 23] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_poseidon_external_relation
  unfold Ins at hp
  read_wires
  all_wires hp
  step*
  close_upd

set_option maxHeartbeats 2000000 in
theorem ref_int_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params) (diag : Array U4 4#usize)
    (hdg : ∀ k < 4, RV (diag.val[k]!) (DG k)) :
    reference_relations.accumulate_poseidon_internal_relation p evals d diag ⦃ ev =>
      Upd evals ev [30, 29, 28, 27] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_poseidon_internal_relation
  unfold Ins at hp
  read_wires
  all_wires hp
  have := hdg 0 (by decide)
  have := hdg 1 (by decide)
  have := hdg 2 (by decide)
  have := hdg 3 (by decide)
  step*
  close_upd

@[step] theorem zr_clone (a : U4) (x : F) (ha : RV a x) :
    reference_relations.Zr.Insts.CoreCloneClone.clone a ⦃ z => RV z x ⦄ := by
  unfold reference_relations.Zr.Insts.CoreCloneClone.clone
    crypto_bigint.uint.Uint.Insts.CoreCloneClone.clone
  simpa using ha

/-- An update holds for any list with the same members. -/
theorem Upd.congr {evals ev : Evals} {T T' : List ℕ} {f : ℕ → F} (h : Upd evals ev T f)
    (e : ∀ k, k ∈ T ↔ k ∈ T') : Upd evals ev T' f :=
  ⟨fun k hk => h.1 k (by rwa [e]), fun k hk => h.2 k (by rwa [e])⟩

/-- Two updates in sequence. -/
theorem Upd.trans {e0 e1 e2 : Evals} {T1 T2 : List ℕ} {f : ℕ → F} (h1 : Upd e0 e1 T1 f)
    (h2 : Upd e1 e2 T2 f) : Upd e0 e2 (T2 ++ T1) f := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · simp only [List.mem_append, not_or] at hk
    rw [h2.1 k hk.1, h1.1 k hk.2]
  · by_cases e : k ∈ T2
    · exact h2.2 k e
    · rw [h2.1 k e]; exact h1.2 k (by simpa [e] using hk)

/-! Delta range: the nested loops. -/

/-- `negs[n]` of the reference delta-range loop. -/
def NEG : ℕ → F
  | 0 => -1
  | 1 => -2
  | _ => -3

/-- `δ` times the first `n` factors `δ + NEG m`. -/
def rc (δ : F) : ℕ → F
  | 0 => δ
  | n + 1 => rc δ n * (δ + NEG n)

/-- The four deltas of the delta-range relation. -/
def DL (P : ℕ → F) : ℕ → F
  | 0 => P 29 - P 28
  | 1 => P 30 - P 29
  | 2 => P 31 - P 30
  | _ => P 36 - P 31

theorem slot_range (P : ℕ → F) (R : Params) (D : F) (k : ℕ) (hk : k < 4) :
    slot P R D (8 + k) = rc (DL P k) 3 * (P 22 * D) := by
  interval_cases k <;> simp [slot, DL, rc, NEG, rangeCheck]

theorem ref_range_inner (deltas : Array U4 4#usize) (negs : Array U4 3#usize) (i : Usize)
    (δ : F) (hδ : RV (deltas.val[i.val]!) δ) (hi : i.val < 4)
    (hn : ∀ k < 3, RV (negs.val[k]!) (NEG k)) (acc : U4) (n : Usize) (hn3 : n.val ≤ 3)
    (hacc : RV acc (rc δ n.val)) :
    reference_relations.accumulate_delta_range_relation_loop0_loop0 deltas negs i acc n
      ⦃ z => RV z (rc δ 3) ⦄ := by
  unfold reference_relations.accumulate_delta_range_relation_loop0_loop0
  apply loop.spec_decr_nat (measure := fun s => 3 - s.2.val)
    (inv := fun s => s.2.val ≤ 3 ∧ RV s.1 (rc δ s.2.val))
  · rintro ⟨a, m⟩ ⟨hm, ha⟩
    unfold reference_relations.accumulate_delta_range_relation_loop0_loop0.body
    dsimp only at hm ha ⊢
    split
    · have hm3 : m.val < 3 := by scalar_tac
      simp (disch := scalar_tac) only [index_ok]
      have hneg := hn m.val hm3
      step as ⟨z, hz⟩
      step as ⟨a1, ha1⟩
      step as ⟨m1, hm1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hm1]; exact ha1
    · have : m.val = 3 := by scalar_tac
      simp only [spec_ok]; rwa [this] at ha
  · exact ⟨hn3, hacc⟩

theorem ref_range_outer (deltas : Array U4 4#usize) (negs : Array U4 3#usize) (q : U4)
    (P : ℕ → F) (R : Params) (D : F) (hq : RV q (P 22 * D))
    (hdl : ∀ k < 4, RV (deltas.val[k]!) (DL P k)) (hn : ∀ k < 3, RV (negs.val[k]!) (NEG k))
    (evals : Evals) :
    reference_relations.accumulate_delta_range_relation_loop0 evals deltas negs q 0#usize
      ⦃ ev => Upd evals ev ((List.range 4).map (8 + ·)) (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_delta_range_relation_loop0
  apply loop.spec_decr_nat (measure := fun s => 4 - s.2.val)
    (inv := fun s => s.2.val ≤ 4 ∧
      Upd evals s.1 ((List.range s.2.val).map (8 + ·)) (slot P R D))
  · rintro ⟨ev, i⟩ ⟨hi, hu⟩
    unfold reference_relations.accumulate_delta_range_relation_loop0.body
    dsimp only at hi hu ⊢
    split
    · have hi4 : i.val < 4 := by scalar_tac
      simp (disch := scalar_tac) only [index_ok]
      have hδ := hdl i.val hi4
      step as ⟨a, ha⟩
      step with ref_range_inner deltas negs i (DL P i.val) hδ hi4 hn a 0#usize (by simp)
        (by simpa [rc] using ha) as ⟨a1, ha1⟩
      step as ⟨z, hz⟩
      step as ⟨i1, hi1⟩
      step as ⟨ev1, hev1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hev1]
      refine Upd.congr (upd_set hu i1 (by scalar_tac) (RV.of_eq hz ?_)) ?_
      · have e1 : i1.val = 8 + i.val := by scalar_tac
        rw [e1, slot_range P R D i.val hi4]
      · intro k
        have e2 : i2.val = i.val + 1 := by scalar_tac
        have e1 : i1.val = 8 + i.val := by scalar_tac
        simp only [e2, e1, List.range_succ, List.map_append, List.mem_cons, List.mem_append,
          List.map_cons, List.map_nil, List.not_mem_nil, or_false]
        tauto
    · have : i.val = 4 := by scalar_tac
      simp only [spec_ok]; rwa [this] at hu
  · exact ⟨by simp, by simpa using upd_nil evals (slot P R D)⟩

theorem ref_range_spec (p : Array U4 41#usize) (evals : Evals) (d : U4) (P : ℕ → F) (D : F)
    (hp : Ins p P) (hd : RV d D) (R : Params) :
    reference_relations.accumulate_delta_range_relation p evals d ⦃ ev =>
      Upd evals ev [11, 10, 9, 8] (slot P R D) ⦄ := by
  unfold reference_relations.accumulate_delta_range_relation
  unfold Ins at hp
  read_wires
  all_wires hp
  step*
  apply spec_mono (ref_range_outer _ _ _ P R D ‹_› ?_ ?_ evals)
  · intro ev h
    rw [show (List.range 4).map (8 + ·) = [8, 9, 10, 11] from rfl] at h
    exact Upd.congr h (by
      intro k; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · intro k hk; interval_cases k <;> simpa [DL] using ‹_›
  · intro k hk; interval_cases k <;> simpa [NEG] using ‹_›

/-! Batching and the whole reference evaluation. -/

theorem ref_batch_spec (ev : Evals) (al : Array U4 30#usize) (f A : ℕ → F)
    (hev : ∀ k < 31, RV (ev.val[k]!) (f k)) (hal : ∀ k < 30, RV (al.val[k]!) (A k)) :
    reference_relations.scale_and_batch_subrelations ev al ⦃ z =>
      RV z (f 0 + ∑ k ∈ Finset.range 30, f (k + 1) * A k) ⦄ := by
  unfold reference_relations.scale_and_batch_subrelations
    reference_relations.scale_and_batch_subrelations_loop
  simp (disch := scalar_tac) only [index_ok]
  step with zr_clone _ (f 0) (hev (0#usize).val (by decide)) as ⟨a, ha⟩
  apply loop.spec_decr_nat (measure := fun s => 30 - s.2.val)
    (inv := fun s => s.2.val ≤ 30 ∧
      RV s.1 (f 0 + ∑ k ∈ Finset.range s.2.val, f (k + 1) * A k))
  · rintro ⟨acc, i⟩ ⟨hi, hacc⟩
    unfold reference_relations.scale_and_batch_subrelations_loop.body
    dsimp only at hi hacc ⊢
    simp only [reference_relations.NUMBER_OF_ALPHAS]
    split
    · have hi30 : i.val < 30 := by scalar_tac
      step as ⟨i1, hi1⟩
      simp (disch := scalar_tac) only [index_ok]
      have h1 := hev i1.val (by scalar_tac)
      have h2 := hal i.val hi30
      step as ⟨z, hz⟩
      step as ⟨acc1, hacc1⟩
      refine ⟨by scalar_tac, RV.of_eq hacc1 ?_, by scalar_tac⟩
      rw [hi1, Finset.sum_range_succ]; ring
    · have : i.val = 30 := by scalar_tac
      simp only [spec_ok]; rwa [this] at hacc
  · exact ⟨by simp, by simpa using ha⟩

theorem zr_zero_array (N : Usize) : reference_relations.Zr.zero_array N ⦃ _ => True ⦄ := by
  unfold reference_relations.Zr.zero_array
  step as ⟨z, _⟩

/-- The reference evaluation is develop's batched sum. -/
theorem ref_spec (p : Array U4 41#usize) (rp : reference_relations.RelationParameters)
    (al : Array U4 30#usize) (d : U4) (P : ℕ → F) (R : Params) (A : ℕ → F) (D : F)
    (hp : Ins p P) (hrp : PV rp R) (hal : ∀ k < 30, RV (al.val[k]!) (A k)) (hd : RV d D) :
    reference_relations.accumulate_relation_evaluations p rp al d ⦃ z =>
      RV z (devSum P R A D) ⦄ := by
  unfold reference_relations.accumulate_relation_evaluations
  step with zr_zero_array as ⟨e0⟩
  step with zr_diag as ⟨dg, hdg⟩
  step with ref_arith_spec p e0 d P D hp hd R as ⟨e1, h1⟩
  step with ref_perm_spec p e1 d P D hp hd R rp hrp as ⟨e2, h2⟩
  step with ref_lookup_spec p e2 d P D hp hd R rp hrp as ⟨e3, h3⟩
  step with ref_range_spec p e3 d P D hp hd R as ⟨e4, h4⟩
  step with ref_ell_spec p e4 d P D hp hd R as ⟨e5, h5⟩
  step with ref_mem_spec p e5 d P D hp hd R rp hrp as ⟨e6, h6⟩
  step with ref_rom_spec p e6 d P D hp hd R rp hrp as ⟨e7, h7⟩
  step with ref_nnf_spec p e7 d P D hp hd R as ⟨e8, h8⟩
  step with ref_ext_spec p e8 d P D hp hd R as ⟨e9, h9⟩
  step with ref_int_spec p e9 d P D hp hd R dg hdg as ⟨e10, h10⟩
  have hall := (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans
    h8).trans h9).trans h10)
  apply spec_mono (ref_batch_spec e10 al (slot P R D) A ?_ hal)
  · intro z hz; exact hz
  · intro k hk; exact hall.2 k (by simp; omega)

end Rel
