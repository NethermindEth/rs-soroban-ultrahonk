import FieldProof.ShpleminiRef
import FieldProof.Negate
/-! The spec of the reference `evals_consistency` in `src/reference_consistency.rs`, which the
reference `batch_opening_claim` calls for a ZK proof: the result is the model's `refOutcome`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Shplemini

open Claims (U4)
open Negate (ok_of_spec)
open Sumcheck (F mul_mod_F add_mod_F sub_mod_F one_F)
open Consistency (fa Red gi lam den_ne is_zero_F)

/-- The result that develop's consistency check gives for the model's outcome. -/
def consRes : Consistency.Outcome → core.result.Result Unit reference_error.VerifyError
  | .Accept => .Ok ()
  | .GeminiChallengeInSubgroup => .Err .GeminiChallengeInSubgroup
  | .ConsistencyCheckFailed => .Err .ConsistencyCheckFailed

/-- develop's check returns `refOutcome` of its inputs, for inputs below `r` and `n ≤ 25`. -/
theorem evals_consistency_spec (ev : Array U4 4#usize) (x : U4) (u : Array U4 25#usize) (le : U4)
    (n : Usize) (hn : n.val ≤ 25) (hev : Red ev 4) (hx : u256 x < r) (hle : u256 le < r) :
    reference_consistency.evals_consistency ev x u le n ⦃ o =>
      o = consRes (Consistency.refOutcome (fa ev) (u256 x) (fa u) (u256 le) n.val) ⦄ := by
  obtain ⟨o, hoe, ho, ho'⟩ := ok_of_spec one_F
  obtain ⟨z0, hz0e, hz0⟩ := ok_of_spec Claims.zero_spec
  obtain ⟨g1, hg1e, hg1, hg1'⟩ := ok_of_spec Consistency.ref_gi_spec
  obtain ⟨p, hpe, hp, hp'⟩ := ok_of_spec (Consistency.pow_256_spec x)
  obtain ⟨z, hze, hz, hz'⟩ := ok_of_spec (sub_mod_F p o hp ho)
  have hzx : (u256 z : F) = (u256 x : F) ^ 256 - 1 := by rw [hz', hp', ho']
  obtain ⟨b, hbe, hb⟩ := ok_of_spec (is_zero_F z hz)
  unfold reference_consistency.evals_consistency
  simp only [hoe, hz0e, hg1e, hpe, hze, hbe, bind_ok]
  split
  · rename_i h
    simp only [spec_ok]
    rw [Consistency.refOutcome, ite_eq_left (by rw [← hzx]; exact hb.mp h)]; rfl
  · rename_i h
    have hX : (u256 x : F) ^ 256 - 1 ≠ 0 := fun e => h (hb.mpr (by rw [hzx, e]))
    step as ⟨a0, ha0⟩
    step with Consistency.lagrange_spec u n hn o z0 ho ho' hz0 a0 ha0 as ⟨lag, hlr, hlag⟩
    step with Consistency.denominators_spec x o z0 g1 ho ho' hg1 hg1' as ⟨dd, hdr, hdd⟩
    simp only [reference_consistency.SUBGROUP_SIZE]
    step with batch_inverse_spec dd (Array.repeat 256#usize z0) 256#usize (by simp)
      (by simpa using hdr) as ⟨bb, w, hbb, hwv⟩
    have hbt : bb = true := hbb.mpr fun i hi => by
      have hi' : i < 256 := by simpa using hi
      rw [hdd i hi']; exact den_ne _ hX i
    subst hbt
    have hwv := hwv rfl
    simp only [↓reduceIte]
    have hW : ∀ i < 256, u256 (w.val[i]!) < r ∧ fa w i = (Consistency.den (u256 x) i)⁻¹ :=
      fun i hi => by
        have h1 := hwv i (by simpa using hi)
        exact ⟨h1.1, by rw [← hdd i hi]; exact h1.2⟩
    step with Consistency.dot_spec lag w z0 hz0 as ⟨dt, hdt, hdt'⟩
    have hcast : lift (UScalar.cast .U32 (256#usize)) ⦃ c => c.val = 256 ⦄ := by
      simp only [lift, spec_ok]; simp
    step with hcast as ⟨c, hc⟩
    step as ⟨s, hs⟩
    have hs256 : (u256 s : F) = 256 := by rw [hs, hc]; norm_num
    step with Sumcheck.inverse_spec s as ⟨iv, hiv, hiv'⟩
    rw [Sumcheck.pow_r_sub_two, hs256] at hiv'
    step with mul_mod_F z iv as ⟨num, hnum, hnum'⟩
    step with mul_mod_F dt num as ⟨cpe, hcpe, hcpe'⟩
    step as ⟨w0, hw0e⟩
    step with mul_mod_F w0 num as ⟨lf, hlf, hlf'⟩
    step as ⟨i255, hi255⟩
    step as ⟨wl, hwle⟩
    step with mul_mod_F wl num as ⟨ll, hll, hll'⟩
    step as ⟨e2, he2e⟩
    step with mul_mod_F lf e2 as ⟨first, hfirst, hfirst'⟩
    step with sub_mod_F x g1 hx hg1 as ⟨u9, hu9, hu9'⟩
    step as ⟨e1, he1e⟩
    have he2 := idx ev 2 e2 (by scalar_tac) he2e (hev 2 (by omega))
    have he1 := idx ev 1 e1 (by scalar_tac) he1e (hev 1 (by omega))
    step with sub_mod_F e1 e2 he1.1 he2.1 as ⟨u11, hu11, hu11'⟩
    step as ⟨e0, he0e⟩
    have he0 := idx ev 0 e0 (by scalar_tac) he0e (hev 0 (by omega))
    step with mul_mod_F e0 cpe as ⟨u13, hu13, hu13'⟩
    step with sub_mod_F u11 u13 hu11 hu13 as ⟨u14, hu14, hu14'⟩
    step with mul_mod_F u9 u14 as ⟨middle, hmiddle, hmiddle'⟩
    step with add_mod_F first middle hfirst hmiddle as ⟨u17, hu17, hu17'⟩
    step with sub_mod_F e2 le he2.1 hle as ⟨u15, hu15, hu15'⟩
    step with mul_mod_F ll u15 as ⟨last, hlast, hlast'⟩
    step with add_mod_F u17 last hu17 hlast as ⟨u18, hu18, hu18'⟩
    step as ⟨e3, he3e⟩
    have he3 := idx ev 3 e3 (by scalar_tac) he3e (hev 3 (by omega))
    step with mul_mod_F z e3 as ⟨van, hvan, hvan'⟩
    step with sub_mod_F u18 van hu18 hvan as ⟨diff, hdiff, hdiff'⟩
    step with is_zero_F diff hdiff as ⟨b1, hb1⟩
    have hdt2 : (u256 dt : F) =
        ∑ i ∈ Finset.range 256, lam (fa u) n.val i * (Consistency.den (u256 x) i)⁻¹ := by
      rw [hdt']
      exact Consistency.dot_eq (fa u) _ n.val (fa lag) (fa w) hlag fun i hi => (hW i hi).2
    have hw0' : (u256 w0 : F) = (Consistency.den (u256 x) 0)⁻¹ := by
      rw [Consistency.index_eq w 0 w0 (by scalar_tac) hw0e]; exact (hW 0 (by omega)).2
    have hwl' : (u256 wl : F) = (Consistency.den (u256 x) 255)⁻¹ := by
      rw [Consistency.index_eq w _ wl (by scalar_tac) hwle, hi255]; exact (hW 255 (by omega)).2
    have hD : (u256 diff : F) =
        Consistency.naiveDiff (fa ev) (u256 x) (fa u) (u256 le) n.val := by
      unfold Consistency.naiveDiff
      simp only
      simp only [hdiff', hu18', hu17', hfirst', hlf', hw0', hnum', hiv', hzx, he2.2, hmiddle',
        hu9', hg1', hu14', hu11', he1.2, hu13', he0.2, hcpe', hdt2, hlast', hll', hwl', hu15',
        hvan', he3.2]
    split
    · rename_i h1
      simp only [spec_ok]
      rw [Consistency.refOutcome, ite_eq_right hX, ite_eq_left (by rw [← hD]; exact hb1.mp h1)]
      rfl
    · rename_i h1
      simp only [spec_ok]
      rw [Consistency.refOutcome, ite_eq_right hX,
        ite_eq_right (by rw [← hD]; exact fun e => h1 (hb1.mpr e))]
      rfl

end Shplemini
