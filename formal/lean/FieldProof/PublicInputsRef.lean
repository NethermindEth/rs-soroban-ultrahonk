import FieldProof.PublicInputsDefs
import FieldProof.SumcheckRef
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

end PublicInputs
