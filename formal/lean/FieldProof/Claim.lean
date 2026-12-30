import FieldProof.Add
import FieldProof.Library
/-! `check_add_holds`: the claim `claim.check_add` of `src/claim.rs` returns `true` for all inputs. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof Library

namespace Claim

/-- The arkworks modulus and the modulus of `fr_add` are the same words. -/
theorem MODULUS_eq : claim.MODULUS = fr_add.R := by
  unfold claim.MODULUS
    ark_bn254.fields.fr.FrConfig.Insts.Ark_ffFieldsModelsFpMontgomery_backendMontConfig4.MODULUS
    fr_add.R
  rfl

theorem less_spec (x y : U4) : claim.less x y ⦃ b => (b = true ↔ u256 x < u256 y) ⦄ := by
  unfold claim.less crypto_bigint.limb.Limb.ZERO
  step with sbb_spec x y 0#u64 mask_zero as ⟨z, l, hl, h⟩
  rw [bit_zero] at h
  have := wN_lt z.limbs
  have := wN_lt x.limbs
  have := wN_lt y.limbs
  have hne : (l != 0#u64) = true ↔ l.val ≠ 0 := by
    rw [bne_iff_ne]
    exact ⟨fun h e => h (UScalar.eq_of_val_eq e), fun h e => h (by rw [e]; simp)⟩
  rw [hne]
  unfold u256 at *
  rcases bit_cases hl with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e'] at h <;> omega

/-- `==` on an array and itself returns `true`. -/
theorem eq_self_spec (a : Array U64 4#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a a ⦃ b => b = true ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  simp only [↓reduceIte]
  generalize a.val = l
  induction l <;> simp_all [pure]

theorem check_add_true (a b : Array U64 4#usize) : claim.check_add a b ⦃ res => res = true ⦄ := by
  unfold claim.check_add
  step with from_words_spec as ⟨r, hr⟩
  step with from_words_spec as ⟨x, hx⟩
  step with from_words_spec as ⟨y, hy⟩
  have er : u256 r = wN fr_add.R 4 := by rw [u256, wN_congr _ _ 4 hr, MODULUS_eq]
  have ex : u256 x = wN a 4 := wN_congr _ _ 4 hx
  have ey : u256 y = wN b 4 := wN_congr _ _ 4 hy
  step with less_spec as ⟨b1, hb1⟩
  split
  · step with less_spec as ⟨b2, hb2⟩
    split
    · have ha := hb1.mp ‹_›
      have hb := hb2.mp ‹_›
      rw [er, ex] at ha
      rw [er, ey] at hb
      step with add_spec a b ha hb as ⟨c, hc⟩
      step with add_mod_spec x y r (hb1.mp ‹_›) (hb2.mp ‹_›) as ⟨z, hz⟩
      step with to_words_spec as ⟨w, hw⟩
      have e : c = w := by
        apply eq_of_wN
        rw [hc, wN_congr _ _ 4 hw]
        change _ = u256 z
        rw [hz, er, ex, ey]
      rw [e]
      exact eq_self_spec w
    · simp
  · simp

/-- A program whose only result is `v` is `ok v`. -/
theorem eq_ok_of_spec {α : Type} {x : Result α} {v : α} (h : x ⦃ r => r = v ⦄) : x = ok v := by
  cases x with
  | ret a =>
    have ha : a = v := (WP.spec_ok a).mp h
    subst ha
    rfl
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

end Claim

/-- `claim.check_add` returns `true` for every pair of word arrays. -/
theorem check_add_holds : ∀ a b, claim.check_add a b = ok true :=
  fun a b => Claim.eq_ok_of_spec (Claim.check_add_true a b)
