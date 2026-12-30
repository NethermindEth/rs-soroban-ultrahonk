import FieldProof.VkHost
/-! The model of the public-input checks, and the specs of both `check_public_inputs`: the core
reads the words 32 at a time, develop's reference one at a time, and both check that every word
is below `r`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace PublicInputs

open Parser (Canon numAt)

/-- A `usize` fits 64 bits. -/
theorem usize_lt (x : Usize) : x.val < 2 ^ UScalarTy.U64.numBits := by
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;>
    simp only [UScalarTy.numBits, h] at this ⊢ <;> omega

/-- `pi` is a whole number of words, eight fewer than `n`. -/
def LenOk (pi : List U8) (n : ℕ) : Prop :=
  pi.length % 32 = 0 ∧ 8 ≤ n ∧ pi.length / 32 = n - 8

open Classical in
/-- The first check on the inputs `pi` that fails, or `none`. -/
noncomputable def piErr (pi : List U8) (n : ℕ) :
    Option ultrahonk_core.public_inputs.PublicInputsError :=
  if ¬ LenOk pi n then some .PublicInputsLength
  else if ¬ Canon pi 0 (pi.length / 32) then some .NonCanonicalField
  else none

/-- Word `k` of a part of `pf` that starts at word `o`. -/
theorem numAt_part (pf l : List U8) (o e k : ℕ) (h : l = (pf.drop (32 * o)).take e)
    (hk : 32 * (k + 1) ≤ l.length) : numAt l k = numAt pf (o + k) := by
  unfold numAt
  apply Parser.beAcc_congr
  intro j hj
  have hl : l.length = min e (pf.length - 32 * o) := by rw [h]; simp
  rw [getElem!_pos l _ (by omega), getElem!_pos pf _ (by omega)]
  subst h
  simp only [List.getElem_take, List.getElem_drop]
  congr 2; ring

/-- `words_are_canonical` checks every whole word of `data`. -/
theorem words_are_canonical_spec (data : Slice U8) :
    ultrahonk_core.public_inputs.words_are_canonical data ⦃ b =>
      (b = true ↔ Canon data.val 0 (data.length / 32)) ⦄ := by
  unfold ultrahonk_core.public_inputs.words_are_canonical
    ultrahonk_core.public_inputs.words_are_canonical_loop
  apply loop.spec_decr_nat (measure := fun (i : Usize) => data.length / 32 - i.val)
    (inv := fun (i : Usize) => i.val ≤ data.length / 32 ∧ Canon data.val 0 i.val)
  · rintro i ⟨hi, hc⟩
    unfold ultrahonk_core.public_inputs.words_are_canonical_loop.body
    simp only [Parser.fes]
    step as ⟨n, hn⟩
    split
    · have hil : i.val < data.length / 32 := by scalar_tac
      step as ⟨s, hs⟩
      step as ⟨e, he⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨w, hw, hwl⟩
      have hlen : w.len = 32#usize := by
        apply UScalar.eq_of_val_eq; simp only [Slice.len_val]; scalar_tac
      rw [core.array.TryFromSharedArraySlice.try_from, dite_eq_left hlen]
      simp only [bind_ok, core.result.Result.unwrap]
      step with Parser.fr_is_canonical_spec as ⟨b, hb⟩
      rw [Parser.beNum_of_seg data.val i.val _ (by
        rw [Array.from_val, hw, he, hs]
        simp only [Tx.seg, List.slice]
        congr 1 <;> [omega; (congr 1; omega)]) (by
        have : data.val.length = data.length := rfl
        omega)] at hb
      split
      · step as ⟨j, hj⟩
        refine ⟨by omega, ?_, by omega⟩
        intro k hk
        by_cases hki : k = i.val
        · subst hki; rw [Nat.zero_add]; exact hb.mp (by assumption)
        · exact hc k (by omega)
      · simp only [spec_ok, Bool.false_eq_true, false_iff]
        intro h
        have := h i.val hil
        rw [Nat.zero_add] at this
        simp_all
    · have : i.val = data.length / 32 := by scalar_tac
      simp only [spec_ok, true_iff]
      rw [this] at hc; exact hc
  · exact ⟨by simp, fun k hk => by simp at hk⟩

/-- A `HostLog` as the public inputs. -/
abbrev LP := host_log.HostLog.Insts.Ultrahonk_corePublic_inputsPublicInputs

/-- `read` fills `out` with the bytes from `start` on. -/
theorem read_spec (log : host_log.HostLog) (start : Usize) (out : Slice U8)
    (h : start.val + out.length ≤ log.public_inputs.length) :
    LP.read log start out ⦃ s =>
      s.val = (log.public_inputs.val.drop start.val).take out.length ⦄ := by
  show host_log.HostLog.Insts.Ultrahonk_corePublic_inputsPublicInputs.read log start out ⦃ _ ⦄
  unfold host_log.HostLog.Insts.Ultrahonk_corePublic_inputsPublicInputs.read
  dsimp only
  step as ⟨stop, hstop⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨w, hw, hwl⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ out w (by scalar_tac) as ⟨s, hs⟩
  rw [hs, hw]
  simp only [List.slice]
  congr 1; scalar_tac

section
variable {pi : List U8} {n : ℕ}

theorem piErr_len (h : ¬ LenOk pi n) : piErr pi n = some .PublicInputsLength := by
  simp [piErr, h]

theorem piErr_canon (h : LenOk pi n) (h1 : ¬ Canon pi 0 (pi.length / 32)) :
    piErr pi n = some .NonCanonicalField := by
  simp [piErr, h, h1]

theorem piErr_none (h : LenOk pi n) (h1 : Canon pi 0 (pi.length / 32)) : piErr pi n = none := by
  simp [piErr, h, h1]

end

/-- The core's `check_public_inputs` returns the first check that fails. -/
theorem core_check_spec (log : host_log.HostLog) (n : U64) :
    ultrahonk_core.public_inputs.check_public_inputs LP log n ⦃ res =>
      match res with
      | .Ok () => piErr log.public_inputs.val n.val = none
      | .Err e => piErr log.public_inputs.val n.val = some e ⦄ := by
  unfold ultrahonk_core.public_inputs.check_public_inputs
  have hpl : log.public_inputs.val.length = log.public_inputs.length := rfl
  simp only [host_log.HostLog.Insts.Ultrahonk_corePublic_inputsPublicInputs.byte_len, bind_ok,
    Parser.fes]
  step as ⟨rest, hrest⟩
  step as ⟨c8, hc8⟩
  have hc8 : c8.val = 8 := by simp [hc8, ultrahonk_core.types.PAIRING_POINTS_SIZE]
  split
  · rename_i h
    simp only [spec_ok]
    apply piErr_len
    rintro ⟨h', _⟩
    simp only [bne_iff_ne, ne_eq] at h
    exact h (UScalar.eq_of_val_eq (by rw [hrest]; simpa using h'))
  rename_i h0
  have h0 : log.public_inputs.val.length % 32 = 0 := by
    simp only [bne_iff_ne, ne_eq, not_not] at h0
    rw [h0] at hrest; simpa using hrest.symm
  split
  · simp only [spec_ok]
    apply piErr_len
    rintro ⟨_, h', _⟩
    scalar_tac
  rename_i h8
  step as ⟨q, hq⟩
  have hq : q.val = log.public_inputs.val.length / 32 := by simpa using hq
  step as ⟨q1, hq1⟩
  have hq1 : q1.val = q.val := by
    rw [hq1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt q)
  step as ⟨m, hm⟩
  split
  · rename_i h
    simp only [spec_ok]
    apply piErr_len
    rintro ⟨_, _, h'⟩
    simp only [bne_iff_ne, ne_eq] at h
    exact h (UScalar.eq_of_val_eq (by omega))
  rename_i hne
  have hne : q1.val = m.val := by
    simp only [bne_iff_ne, ne_eq, not_not] at hne; rw [hne]
  have hLen : LenOk log.public_inputs.val n.val := ⟨h0, by scalar_tac, by omega⟩
  unfold ultrahonk_core.public_inputs.check_public_inputs_loop
  apply loop.spec_decr_nat
    (measure := fun (st : Array U8 1024#usize × Usize) => log.public_inputs.length - st.2.val)
    (inv := fun st => st.2.val ≤ log.public_inputs.length ∧ st.2.val % 32 = 0 ∧
      Canon log.public_inputs.val 0 (st.2.val / 32))
  · rintro ⟨buf, start⟩ ⟨hs, hs32, hcan⟩
    unfold ultrahonk_core.public_inputs.check_public_inputs_loop.body
    dsimp only at hs hs32 hcan ⊢
    split
    swap
    · have : start.val = log.public_inputs.length := by scalar_tac
      simp only [spec_ok]
      rw [this] at hcan
      exact piErr_none hLen hcan
    rename_i hlt
    step as ⟨left, hleft⟩
    apply spec_bind (Pₘ := fun (c : Usize) => 0 < c.val ∧ c.val ≤ 1024 ∧ c.val % 32 = 0 ∧
      start.val + c.val ≤ log.public_inputs.length)
    · simp only [ultrahonk_core.public_inputs.BYTES_PER_READ]
      split <;> simp only [spec_ok] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> scalar_tac
    rintro count ⟨c1, c2, c3, c4⟩
    step as ⟨s, back, hsv, _, hback'⟩
    have hsl : s.length = count.val := by scalar_tac
    step with read_spec log start s (by rw [hsl]; exact c4) as ⟨s1, hs1⟩
    rw [hsl] at hs1
    have hs1l : s1.val.length = count.val := by
      rw [hs1]; simp; omega
    step as ⟨s2, hs2⟩
    have hs2v : s2.val = s1.val := by
      have hbl : buf.val.length = 1024 := by simp
      rw [hs2, Array.val_to_slice, hback', Tx.setSlice_eq _ _ _ (by omega)]
      simp only [List.slice, List.take_zero, List.nil_append, List.drop_zero, Nat.sub_zero]
      rw [← hs1l, List.take_left']
      rfl
    step with words_are_canonical_spec s2 as ⟨b, hb⟩
    have hs2l : s2.length = count.val := by
      show s2.val.length = _; rw [hs2v, hs1l]
    rw [hs2l] at hb
    have hw : ∀ k < count.val / 32, numAt s2.val k =
        numAt log.public_inputs.val (start.val / 32 + k) := fun k hk =>
      numAt_part _ _ _ count.val k (by rw [hs2v, hs1]; congr 2; omega)
        (by rw [hs2v, hs1l]; omega)
    split
    · rename_i hbt
      step as ⟨start1, hst⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro k hk
      rw [Nat.zero_add]
      by_cases hks : k < start.val / 32
      · have := hcan k hks; rwa [Nat.zero_add] at this
      · have := hb.mp hbt (k - start.val / 32) (by omega)
        rw [Nat.zero_add, hw _ (by omega)] at this
        rwa [show start.val / 32 + (k - start.val / 32) = k by omega] at this
    · rename_i hbf
      simp only [spec_ok]
      apply piErr_canon hLen
      intro hall
      apply hbf
      rw [hb]
      intro k hk
      rw [Nat.zero_add, hw k hk]
      have := hall (start.val / 32 + k) (by omega)
      rwa [Nat.zero_add] at this
  · exact ⟨by simp, by simp, fun k hk => by simp at hk⟩

/-- The core variant of a reference error of `public_inputs_valid`. -/
def OkErr (pi : List U8) (n : ℕ) : reference_error.VerifyError → Prop
  | .PublicInputsLength => piErr pi n = some .PublicInputsLength
  | .NonCanonicalField => piErr pi n = some .NonCanonicalField
  | _ => False

/-- The reference's `public_inputs_valid` returns the first check that fails. -/
theorem ref_check_spec (pi : Slice U8) (vk : reference_shplemini.VerificationKey) :
    reference_public_inputs.public_inputs_valid pi vk ⦃ res =>
      match res with
      | .Ok () => piErr pi.val vk.num_public_inputs.val = none
      | .Err e => OkErr pi.val vk.num_public_inputs.val e ⦄ := by
  unfold reference_public_inputs.public_inputs_valid
  have hpl : pi.val.length = pi.length := rfl
  simp only [reference_transcript.FIELD_ELEMENT_SIZE]
  step as ⟨rest, hrest⟩
  split
  · rename_i h
    simp only [spec_ok]
    apply piErr_len
    rintro ⟨h', _⟩
    simp only [bne_iff_ne, ne_eq] at h
    exact h (UScalar.eq_of_val_eq (by rw [hrest]; simpa using h'))
  rename_i h0
  have h0 : pi.val.length % 32 = 0 := by
    simp only [bne_iff_ne, ne_eq, not_not] at h0
    rw [h0] at hrest; simpa using hrest.symm
  step as ⟨c8, hc8⟩
  have hc8 : c8.val = 8 := by simp [hc8, reference_public_inputs.PAIRING_POINTS_SIZE]
  split
  · simp only [spec_ok]
    apply piErr_len
    rintro ⟨_, h', _⟩
    scalar_tac
  rename_i h8
  step as ⟨c8', hc8'⟩
  have hc8' : c8'.val = 8 := by simp [hc8', reference_public_inputs.PAIRING_POINTS_SIZE]
  step as ⟨m, hm⟩
  step as ⟨q, hq⟩
  have hq : q.val = pi.val.length / 32 := by simpa using hq
  step as ⟨q1, hq1⟩
  have hq1 : q1.val = q.val := by
    rw [hq1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (usize_lt q)
  split
  · rename_i h
    simp only [spec_ok]
    apply piErr_len
    rintro ⟨_, _, h'⟩
    simp only [bne_iff_ne, ne_eq] at h
    exact h (UScalar.eq_of_val_eq (by omega))
  rename_i hne
  have hne : q1.val = m.val := by
    simp only [bne_iff_ne, ne_eq, not_not] at hne; rw [hne]
  have hLen : LenOk pi.val vk.num_public_inputs.val := ⟨h0, by scalar_tac, by omega⟩
  step with Library.R_spec as ⟨md, hmd⟩
  unfold reference_public_inputs.public_inputs_valid_loop
  apply loop.spec_decr_nat
    (measure := fun (st : reference_transcript.Reader × Usize) => q.val - st.2.val)
    (inv := fun st => st.2.val ≤ q.val ∧ st.1.pos.val = 32 * st.2.val ∧ Canon pi.val 0 st.2.val)
  · rintro ⟨rd, i⟩ ⟨hi, hp, hcan⟩
    unfold reference_public_inputs.public_inputs_valid_loop.body
    dsimp only at hi hp hcan ⊢
    split
    swap
    · have : i.val = q.val := by scalar_tac
      simp only [spec_ok]
      rw [this, hq] at hcan
      exact piErr_none hLen hcan
    have hiq : i.val < q.val := by scalar_tac
    step with Parser.ref_word_spec rd pi i.val hp (by omega) as ⟨w, rd1, hw, hp1⟩
    step with Tx.be_number_spec w as ⟨u, hu⟩
    step with Library.less_spec u md as ⟨b, hb⟩
    rw [hu, hmd, Parser.beNum_of_seg pi.val i.val w hw (by omega)] at hb
    split
    · step as ⟨i1, hi1⟩
      refine ⟨by omega, by rw [hp1, hi1], ?_, by omega⟩
      intro k hk
      by_cases hki : k = i.val
      · subst hki; rw [Nat.zero_add]; exact hb.mp (by assumption)
      · exact hcan k (by omega)
    · rename_i hbf
      simp only [spec_ok]
      apply piErr_canon hLen
      intro hall
      apply hbf
      rw [hb]
      have := hall i.val (by omega)
      rwa [Nat.zero_add] at this
  · exact ⟨by simp, by simp, fun k hk => by simp at hk⟩

/-- develop's error of the same name. -/
def errOf : ultrahonk_core.public_inputs.PublicInputsError → reference_error.VerifyError
  | .PublicInputsLength => .PublicInputsLength
  | .NonCanonicalField => .NonCanonicalField

/-- The public-input stage from any log. The core's `check_public_inputs` takes the log by shared
reference and the reference takes none, so neither side makes a call. Both accept, and then every
word is below `r`, or both reject with the same error. -/
theorem check_stage (log : host_log.HostLog) (n : U64) :
    ultrahonk_core.public_inputs.check_public_inputs LP log n ⦃ ours =>
      ∀ vk : reference_shplemini.VerificationKey, vk.num_public_inputs = n →
      reference_public_inputs.public_inputs_valid log.public_inputs vk ⦃ theirs =>
        match ours, theirs with
        | .Ok (), .Ok () => LenOk log.public_inputs.val n.val ∧
            Canon log.public_inputs.val 0 (log.public_inputs.val.length / 32)
        | .Err e, .Err e' => errOf e = e'
        | _, _ => False ⦄ ⦄ := by
  apply spec_mono (core_check_spec log _)
  intro a ha vk hn
  subst hn
  apply spec_mono (ref_check_spec log.public_inputs vk)
  intro b hb
  rcases a with u | e <;> rcases b with u' | e'
  · dsimp only at ha ⊢
    unfold piErr at ha
    split at ha
    · simp at ha
    · split at ha
      · simp at ha
      · constructor <;> simp_all
  · exfalso; cases e' <;> simp_all [OkErr]
  · dsimp only at ha hb; rw [hb] at ha; simp at ha
  · dsimp only at ha hb
    cases e' <;> simp only [OkErr] at hb <;> rw [hb] at ha <;>
      simp only [Option.some.injEq] at ha <;> subst ha <;>
      rfl

end PublicInputs
