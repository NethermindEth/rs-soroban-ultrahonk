import FieldProof.PublicInputsAlgebra
import FieldProof.ConsistencyCoreOps
/-! Specs of develop's public-input delta in `src/reference_public_inputs.rs`: it follows the
field model `run` and returns `refDelta`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace PublicInputs

open Claims (U4)
open Sumcheck (F)

/-- The bytes of a word, as numbers. -/
def bytes (w : Array U8 32#usize) (k : ℕ) : ℕ := (w.val[k]!).val

/-- The big-endian number of 32 bytes, read byte by byte, is `beNum`. -/
theorem beAcc_32 (w : Array U8 32#usize) : beAcc (bytes w) 32 = Consistency.Core.beNum w := by
  simp only [beAcc, bytes, Consistency.Core.beNum, Sumcheck.beWord]
  ring

/-- `be_number w` is the big-endian number of `w`. -/
theorem be_number_spec (w : Array U8 32#usize) :
    reference_transcript.be_number w ⦃ n => u256 n = Consistency.Core.beNum w ⦄ := by
  unfold reference_transcript.be_number reference_transcript.be_number_loop
  step with Claims.zero_spec as ⟨z, hz⟩
  have hb : ∀ k, bytes w k < 256 := fun k => by unfold bytes; scalar_tac
  apply spec_mono (P₀ := fun n => u256 n = beAcc (bytes w) 32)
  · apply loop.spec_decr_nat (measure := fun s => 32 - s.2.val)
      (inv := fun s => s.2.val ≤ 32 ∧ u256 s.1 = beAcc (bytes w) s.2.val)
    · rintro ⟨n, i⟩ ⟨hi, hn⟩
      unfold reference_transcript.be_number_loop.body
      dsimp only at hi hn ⊢
      split
      · have hi32 : i.val < 32 := by scalar_tac
        step with Library.from_u32_spec as ⟨c, hc⟩
        step with Library.wrapping_mul_spec as ⟨m, hm⟩
        step as ⟨x, hx⟩
        step as ⟨y, hy⟩
        step with Library.from_u32_spec as ⟨d, hd⟩
        step with Library.wrapping_add_spec as ⟨n1, hn1⟩
        step as ⟨i1, hi1⟩
        have hlt := beAcc_lt (bytes w) hb i.val
        have hpow : 256 ^ i.val * 256 ≤ 2 ^ 256 := by
          rw [← pow_succ, show (2 : ℕ) ^ 256 = 256 ^ 32 by norm_num]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hxv : x.val = bytes w i.val := by
          unfold bytes; rw [hx, getElem!_pos]
        have hyv : y.val = x.val := by
          rw [hy]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
        have hx256 := hb i.val
        have hm' : u256 m = beAcc (bytes w) i.val * 256 := by
          rw [hm, hn, hc]; simp only [UScalar.val]
          exact Nat.mod_eq_of_lt (by nlinarith)
        refine ⟨by omega, ?_, by omega⟩
        rw [hn1, hm', hd, hyv, hxv, hi1]
        simp only [beAcc]
        exact Nat.mod_eq_of_lt (by nlinarith)
      · have : i.val = 32 := by scalar_tac
        simp only [spec_ok]
        rw [this] at hn; exact hn
    · exact ⟨by simp, by rw [hz]; rfl⟩
  · intro n hn
    rw [hn, beAcc_32]

/-- `decode w` is the big-endian number of `w`, reduced modulo `r`. -/
theorem decode_spec (w : Array U8 32#usize) :
    reference_transcript.decode w ⦃ z =>
      u256 z < r ∧ (u256 z : F) = (Consistency.Core.beNum w : F) ⦄ := by
  unfold reference_transcript.decode
  apply spec_bind (be_number_spec w)
  intro n hn
  apply spec_mono (Library.reduce_spec n)
  intro u hu
  refine ⟨by rw [hu]; exact Claims.lt_r_of_mod _, ?_⟩
  rw [hu, Sumcheck.cast_mod, hn]

/-- `from_u64 x` holds `x`, below `r`. -/
theorem from_u64_spec (x : U64) :
    reference_public_inputs.from_u64 x ⦃ z => u256 z < r ∧ (u256 z : F) = (x.val : F) ⦄ := by
  unfold reference_public_inputs.from_u64
  apply spec_mono (Library.from_words_spec _)
  intro z hz
  have e : u256 z = x.val := by
    rw [Library.words_of_u256, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega),
      hz 3 (by omega)]
    simp [Library.W, Array.make]
  have : x.val < 2^64 := by scalar_tac
  refine ⟨by rw [e]; unfold r; omega, by rw [e]⟩

/-- The separator is `2^28`. -/
theorem separator_eq :
    reference_public_inputs.PERMUTATION_ARGUMENT_VALUE_SEPARATOR = ok (268435456#u64) := by
  unfold reference_public_inputs.PERMUTATION_ARGUMENT_VALUE_SEPARATOR
  rfl

/-- Library integers below `r` that hold the model values `s`. -/
def RRep (p : reference_public_inputs.Products) (s : St) : Prop :=
  u256 p.numerator < r ∧ u256 p.denominator < r ∧ u256 p.numerator_acc < r ∧
    u256 p.denominator_acc < r ∧ (u256 p.numerator : F) = s.num ∧
    (u256 p.denominator : F) = s.den ∧ (u256 p.numerator_acc : F) = s.nacc ∧
    (u256 p.denominator_acc : F) = s.dacc

/-- `absorb` takes one model step. -/
theorem absorb_spec (p : reference_public_inputs.Products) (s : St) (hp : RRep p s) (b x : U4)
    (hb : u256 b < r) (hx : u256 x < r) :
    reference_public_inputs.absorb p b x ⦃ q => RRep q (s.step (u256 b) (u256 x)) ⦄ := by
  obtain ⟨h1, h2, h3, h4, e1, e2, e3, e4⟩ := hp
  unfold reference_public_inputs.absorb
  step with Sumcheck.add_mod_F _ x h3 hx as ⟨a, ha, ea⟩
  step with Sumcheck.mul_mod_F _ a as ⟨c, hc, ec⟩
  step with Sumcheck.add_mod_F _ x h4 hx as ⟨d, hd, ed⟩
  step with Sumcheck.mul_mod_F _ d as ⟨f, hf, ef⟩
  step with Sumcheck.add_mod_F _ b h3 hb as ⟨g, hg, eg⟩
  step with Sumcheck.sub_mod_F _ b h4 hb as ⟨k, hk, ek⟩
  refine ⟨hc, hf, hg, hk, ?_, ?_, ?_, ?_⟩
  · rw [ec, ea, e1, e3]; rfl
  · rw [ef, ed, e2, e4]; rfl
  · rw [eg, e3]; rfl
  · rw [ek, e4]; rfl

/-- The model values of the input words. -/
noncomputable def words (pi : Slice (Array U8 32#usize)) (k : ℕ) : F :=
  (Consistency.Core.beNum (pi.val[k]!) : F)

/-- The model values of library integers. -/
noncomputable def nums {n : Usize} (a : Array U4 n) (k : ℕ) : F := (u256 (a.val[k]!) : F)

/-- `products` follows the model over the words, then the eight limbs. -/
theorem products_spec (pi : Slice (Array U8 32#usize)) (lim : Array U4 8#usize) (b g : U4)
    (off : U64) (hl : ∀ k < 8, u256 (lim.val[k]!) < r) (hb : u256 b < r) (hg : u256 g < r) :
    reference_public_inputs.products pi lim b g off ⦃ p =>
      RRep p (run (u256 b) (nums lim) 8
        (run (u256 b) (words pi) pi.length (init (u256 b) (u256 g) off.val))) ⦄ := by
  unfold reference_public_inputs.products reference_public_inputs.products_loop0
    reference_public_inputs.products_loop1
  step with Sumcheck.one_F as ⟨o, ho, eo⟩
  step with from_u64_spec off as ⟨of, hof, eof⟩
  rw [separator_eq]; simp only [bind_ok]
  step with from_u64_spec as ⟨sp, hsp, esp⟩
  step with Sumcheck.add_mod_F sp of hsp hof as ⟨u, hu, eu⟩
  step with Sumcheck.mul_mod_F b u as ⟨u1, hu1, eu1⟩
  step with Sumcheck.add_mod_F g u1 hg hu1 as ⟨u2, hu2, eu2⟩
  step with Sumcheck.add_mod_F of o hof ho as ⟨u3, hu3, eu3⟩
  step with Sumcheck.mul_mod_F b u3 as ⟨u4, hu4, eu4⟩
  step with Sumcheck.sub_mod_F g u4 hg hu4 as ⟨u5, hu5, eu5⟩
  have h0 : RRep { numerator := o, denominator := o, numerator_acc := u2, denominator_acc := u5 }
      (run (u256 b) (words pi) 0 (init (u256 b) (u256 g) off.val)) := by
    refine ⟨ho, ho, hu2, hu5, eo, eo, ?_, ?_⟩
    · simp only [run, init]; rw [eu2, eu1, eu, esp, eof]; rfl
    · simp only [run, init]; rw [eu5, eu4, eu3, eof, eo]
  apply spec_bind (Pₘ := fun p => RRep p
    (run (u256 b) (words pi) pi.length (init (u256 b) (u256 g) off.val)))
  · apply loop.spec_decr_nat (measure := fun s => pi.length - s.2.val)
      (inv := fun s => s.2.val ≤ pi.length ∧
        RRep s.1 (run (u256 b) (words pi) s.2.val (init (u256 b) (u256 g) off.val)))
    · rintro ⟨p, i⟩ ⟨hi, hp⟩
      unfold reference_public_inputs.products_loop0.body
      dsimp only at hi hp ⊢
      split
      · rename_i hlt
        have hil : i.val < pi.length := by scalar_tac
        step as ⟨w, hw⟩
        step with decode_spec w as ⟨x, hx, ex⟩
        step with absorb_spec p _ hp b x hb hx as ⟨q, hq⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hi1]
        simp only [run]
        convert hq using 2
        rw [ex, words, hw, getElem!_pos]
      · have : i.val = pi.length := by scalar_tac
        simp only [spec_ok]
        rw [this] at hp; exact hp
    · exact ⟨by simp, h0⟩
  · intro p hp
    apply loop.spec_decr_nat (measure := fun s => 8 - s.2.val)
      (inv := fun s => s.2.val ≤ 8 ∧ RRep s.1 (run (u256 b) (nums lim) s.2.val
        (run (u256 b) (words pi) pi.length (init (u256 b) (u256 g) off.val))))
    · rintro ⟨q, j⟩ ⟨hj, hq⟩
      unfold reference_public_inputs.products_loop1.body
      dsimp only at hj hq ⊢
      simp only [reference_public_inputs.PAIRING_POINTS_SIZE]
      split
      · have hj8 : j.val < 8 := by scalar_tac
        step as ⟨x, hx⟩
        have hxv : x = lim.val[j.val]! := by rw [hx, getElem!_pos]
        step with absorb_spec q _ hq b x hb (hxv ▸ hl j.val hj8) as ⟨q1, hq1⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, ?_, by omega⟩
        rw [hj1]
        simp only [run]
        convert hq1 using 2
        rw [nums, hxv]
      · have : j.val = 8 := by scalar_tac
        simp only [spec_ok]
        rw [this] at hq; exact hq
    · exact ⟨by simp, hp⟩

/-- develop's delta is `refDelta` of the model products. -/
theorem ref_delta_spec (pi : Slice (Array U8 32#usize)) (lim : Array U4 8#usize) (b g : U4)
    (off : U64) (hl : ∀ k < 8, u256 (lim.val[k]!) < r) (hb : u256 b < r) (hg : u256 g < r) :
    reference_public_inputs.compute_public_input_delta pi lim b g off ⦃ res =>
      let s := model (u256 b) (u256 g) off.val (words pi) pi.length (nums lim)
      match res with
      | .Err e => e = .InvertOfZero ∧ refDelta s.num s.den = none
      | .Ok z => u256 z < r ∧ refDelta s.num s.den = some (u256 z : F) ⦄ := by
  unfold reference_public_inputs.compute_public_input_delta
  step with products_spec pi lim b g off hl hb hg as ⟨p, hp⟩
  obtain ⟨h1, h2, _, _, e1, e2, _, _⟩ := hp
  step with Sumcheck.is_zero_spec _ h2 as ⟨z, hz⟩
  split
  · rename_i hz1
    simp only [spec_ok, model, refDelta, ← e2, hz.mp hz1, ite_true, and_self]
  · rename_i hz1
    have hne : (u256 p.denominator : F) ≠ 0 := fun h => hz1 (hz.mpr h)
    step with Sumcheck.inverse_spec _ as ⟨v, hv, ev⟩
    step with Sumcheck.mul_mod_F _ v as ⟨m, hm, em⟩
    refine ⟨hm, ?_⟩
    simp only [model, refDelta, ← e2, ← e1, hne, ite_false, em, ev]

end PublicInputs
