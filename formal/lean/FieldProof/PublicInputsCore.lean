import FieldProof.PublicInputsRef
import FieldProof.RelCoreBase
/-! Specs of `ultrahonk_core::public_inputs::PublicInputDelta`: it follows the field model `run`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace PublicInputs

open Sumcheck (F fv Rm)
open Sumcheck.Round (A9)
open Rel.Core (FV)

/-- `Fr::from_u64 x` holds `x`. -/
theorem from_u64_v (x : U64) : ultrahonk_core.field.Fr.from_u64 x ⦃ c => FV c (x.val : F) ⦄ := by
  unfold ultrahonk_core.field.Fr.from_u64
  step with Sumcheck.small_spec x as ⟨a, ha, hv⟩
  have hx : x.val < 2^64 := by scalar_tac
  step with Products.to_mont_spec a ha (by omega) as ⟨c, hc, hm⟩
  exact ⟨hc, by rw [Sumcheck.fv_of_modEq c x.val (by rwa [hv] at hm)]⟩

/-- The big-endian number of 32 bytes is below `2^256`. -/
theorem beNum_lt (w : Array U8 32#usize) : Consistency.Core.beNum w < 2^256 := by
  have hw : ∀ k < 4, Sumcheck.beWord w k < 2^64 := by
    intro k _
    have hb : ∀ j : ℕ, ((w.val[j]!) : U8).val < 256 := fun j => by scalar_tac
    simp only [Sumcheck.beWord]
    have := hb (24 - 8 * k); have := hb (24 - 8 * k + 1); have := hb (24 - 8 * k + 2)
    have := hb (24 - 8 * k + 3); have := hb (24 - 8 * k + 4); have := hb (24 - 8 * k + 5)
    have := hb (24 - 8 * k + 6); have := hb (24 - 8 * k + 7)
    omega
  unfold Consistency.Core.beNum
  have := hw 0 (by omega); have := hw 1 (by omega); have := hw 2 (by omega)
  have := hw 3 (by omega)
  omega

/-- `Fr::from_array w` holds the big-endian number of `w`. -/
theorem from_array_v (w : Array U8 32#usize) :
    ultrahonk_core.field.Fr.from_array w ⦃ f => FV f (Consistency.Core.beNum w : F) ⦄ := by
  unfold ultrahonk_core.field.Fr.from_array
  step with Sumcheck.from_be_bytes_spec w as ⟨l, hl, hv⟩
  have hlv : value l = Consistency.Core.beNum w := by rw [hv]; rfl
  step with Products.to_mont_spec l hl (by rw [hlv]; exact beNum_lt w) as ⟨c, hc, hm⟩
  exact ⟨hc, Sumcheck.fv_of_modEq c _ (by rwa [hlv] at hm)⟩

/-- `Fr == Fr` tests equality in the field. -/
theorem fr_eq_v (a b : A9) (x y : F) (ha : FV a x) (hb : FV b y) :
    ultrahonk_core.field.Fr.Insts.CoreCmpPartialEqFr.eq a b ⦃ e => (e = true ↔ x = y) ⦄ := by
  unfold ultrahonk_core.field.Fr.Insts.CoreCmpPartialEqFr.eq
  apply spec_mono (eq_spec a b ha.1 hb.1)
  intro e he
  rw [he, ← ZMod.natCast_eq_natCast_iff', ← ha.2, ← hb.2]
  unfold fv
  exact ⟨fun h => by rw [h], fun h => mul_right_cancel₀ (inv_ne_zero Sumcheck.Rm_ne) h⟩

/-- The core separator is `2^28`. -/
theorem core_separator_eq :
    ultrahonk_core.public_inputs.PERMUTATION_ARGUMENT_VALUE_SEPARATOR = ok (268435456#u64) := by
  unfold ultrahonk_core.public_inputs.PERMUTATION_ARGUMENT_VALUE_SEPARATOR
  rfl

/-- Reduced fields that hold `beta` and the model values `s`. -/
def CRep (d : ultrahonk_core.public_inputs.PublicInputDelta) (B : F) (s : St) : Prop :=
  FV d.beta B ∧ FV d.numerator s.num ∧ FV d.denominator s.den ∧ FV d.numerator_acc s.nacc ∧
    FV d.denominator_acc s.dacc

/-- `new` holds the empty products. -/
theorem new_v (b g : A9) (B G : F) (hb : FV b B) (hg : FV g G) (off : U64) :
    ultrahonk_core.public_inputs.PublicInputDelta.new b g off ⦃ d =>
      CRep d B (init B G off.val) ⦄ := by
  unfold ultrahonk_core.public_inputs.PublicInputDelta.new
  step with from_u64_v off as ⟨o, ho⟩
  rw [core_separator_eq]; simp only [bind_ok]
  step with from_u64_v as ⟨sp, hsp⟩
  step with Rel.Core.clone_v b B hb as ⟨b1, hb1⟩
  step with Rel.Core.add_os sp o _ _ hsp ho as ⟨f1, hf1⟩
  step with Rel.Core.mul_ff_so b f1 _ _ hb hf1 as ⟨f2, hf2⟩
  step with Rel.Core.add_so g f2 _ _ hg hf2 as ⟨f3, hf3⟩
  step with Rel.Core.add_oo o _ _ _ ho Rel.Core.one_v as ⟨f4, hf4⟩
  step with Rel.Core.mul_ff_so b f4 _ _ hb hf4 as ⟨f5, hf5⟩
  step with Rel.Core.sub_so g f5 _ _ hg hf5 as ⟨f6, hf6⟩
  have e : ((2^28 : ℕ) : F) = ((268435456#u64).val : F) := by norm_num
  refine ⟨hb1, Rel.Core.one_v, Rel.Core.one_v, ?_, ?_⟩
  · simp only [init, e]; exact hf3
  · simp only [init]; exact hf6

/-- `absorb` takes one model step. -/
theorem absorb_v (d : ultrahonk_core.public_inputs.PublicInputDelta) (B : F) (s : St)
    (hd : CRep d B s) (x : A9) (X : F) (hx : FV x X) :
    ultrahonk_core.public_inputs.PublicInputDelta.absorb d x ⦃ d' => CRep d' B (s.step B X) ⦄ := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hd
  unfold ultrahonk_core.public_inputs.PublicInputDelta.absorb
  step*
  exact ⟨h0, by simp_all [St.step]⟩

/-- `finish` returns `coreDelta` of the model products and the hint. -/
theorem finish_v (d : ultrahonk_core.public_inputs.PublicInputDelta) (B : F) (s : St)
    (hd : CRep d B s) (h : A9) (H : F) (hh : FV h H) :
    ultrahonk_core.public_inputs.PublicInputDelta.finish d h ⦃ o =>
      match o with
      | none => coreDelta s.num s.den H = none
      | some c => Valid c ∧ coreDelta s.num s.den H = some (fv c) ⦄ := by
  obtain ⟨_, h1, h2, _, _⟩ := hd
  unfold ultrahonk_core.public_inputs.PublicInputDelta.finish
  step with Rel.Core.mul_ff_ss _ h _ H h2 hh as ⟨p, hp⟩
  step with fr_eq_v p _ _ 1 hp Rel.Core.one_v as ⟨e, he⟩
  split
  · rename_i he1
    step with Rel.Core.mul_ff_ss _ h _ H h1 hh as ⟨c, hc⟩
    exact ⟨hc.1, by simp [coreDelta, he.mp he1, hc.2]⟩
  · rename_i he1
    simp only [spec_ok, coreDelta]
    split_ifs with h'
    · exact absurd (he.mpr h') he1
    · rfl

/-- The model values of an array of `Fr`. -/
noncomputable def frv {n : Usize} (a : Array A9 n) (k : ℕ) : F := fv (a.val[k]!)

end PublicInputs
