import FieldProof.ConsistencyCoreSum
/-! The spec of `ultrahonk_core::consistency::check_evals_consistency`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Consistency.Core

open Sumcheck (F fv pv Rm)
open Sumcheck.Round

/-- The core's result, from the field values of its inputs. -/
noncomputable def coreOutcome (e : ℕ → F) (x : F) (u : ℕ → F) (le : F) (n : ℕ) :
    core.result.Result Unit ultrahonk_core.CheckError :=
  if x ^ 256 - 1 = 0 then .Err .GeminiChallengeInSubgroup
  else if optDiff e x u le n = 0 then .Ok () else .Err .ConsistencyCheckFailed

/-- Entry `k` of an array of `Fr`, in the field. -/
def fr {n : Usize} (a : Array A9 n) (k : ℕ) : F := fv (a.val[k]!)

/-- An index step gives entry `k`. -/
theorem idx_eq {n : Usize} (a : Array A9 n) (k : ℕ) (y : A9) (hk : k < a.val.length)
    (hy : y = a.val[k]) : y = a.val[k]! := by
  rw [hy, getElem!_pos a.val k hk]

/-- The core check returns `coreOutcome` of its inputs, for reduced inputs and `n ≤ 25`. -/
theorem core_check_spec (ev : Array A9 4#usize) (x : A9) (u : Array A9 25#usize) (le : A9)
    (n : Usize) (hn : n.val ≤ 25) (hev : ∀ k < 4, Valid (ev.val[k]!)) (hx : Valid x)
    (hu : ∀ k < 25, Valid (u.val[k]!)) (hle : Valid le) :
    ultrahonk_core.consistency.check_evals_consistency ev x u le n ⦃ res =>
      res = coreOutcome (fr ev) (fv x) (fr u) (fv le) n.val ⦄ := by
  unfold ultrahonk_core.consistency.check_evals_consistency
  obtain ⟨hO, eO⟩ := one_spec
  simp only [ultrahonk_core.types.SUBGROUP_SIZE]
  have hcast : lift (UScalar.cast .U64 (256#usize)) ⦃ c => c.val = 256 ⦄ := by
    simp only [lift, spec_ok]; simp
  step with hcast as ⟨i, hi⟩
  step with pow_o x hx i as ⟨p, hp, hp'⟩
  step with sub_o p _ hp hO as ⟨z, hz, hz'⟩
  have hzx : fv z = fv x ^ 256 - 1 := by rw [hz', hp', hi, eO]
  step with fr_is_zero z hz as ⟨b, hb⟩
  split
  · rename_i h
    simp only [spec_ok]
    rw [coreOutcome, ite_eq_left (by rw [← hzx]; exact hb.mp h)]
  · rename_i h
    have hX : fv x ^ 256 - 1 ≠ 0 := fun e => h (hb.mpr (by rw [hzx, e]))
    step with challenge_sum_o x hx hX u hu n hn as ⟨num, dn, hnum, hdn, hdn', hnum'⟩
    step with fr_sub_lazy x _ hx hO as ⟨d0, hd0, hd0'⟩
    step with generator_o as ⟨g1, hg1, hg1'⟩
    step with mul_ff x g1 hx hg1 as ⟨f2, hf2, hf2'⟩
    step with fr_sub_lazy f2 _ hf2 hO as ⟨dl, hdl, hdl'⟩
    step with mul_fd num d0 hnum hd0 as ⟨f3, hf3, hf3'⟩
    step with add_o f3 dn hf3 hdn as ⟨cn, hcn, hcn'⟩
    step with mul_fd dn d0 hdn hd0 as ⟨cd, hcd, hcd'⟩
    step as ⟨e0, he0e⟩
    step as ⟨e1, he1e⟩
    step as ⟨e2, he2e⟩
    step as ⟨e3, he3e⟩
    have he0v := idx_eq ev 0 e0 (by scalar_tac) he0e
    have he1v := idx_eq ev 1 e1 (by scalar_tac) he1e
    have he2v := idx_eq ev 2 e2 (by scalar_tac) he2e
    have he3v := idx_eq ev 3 e3 (by scalar_tac) he3e
    have hv0 : Valid e0 := he0v ▸ hev 0 (by omega)
    have hv1 : Valid e1 := he1v ▸ hev 1 (by omega)
    have hv2 : Valid e2 := he2v ▸ hev 2 (by omega)
    have hv3 : Valid e3 := he3v ▸ hev 3 (by omega)
    step with mul_fd dn dl hdn hdl as ⟨f4, hf4, hf4'⟩
    step with mul_ff e2 f4 hv2 hf4 as ⟨f5, hf5, hf5'⟩
    step with sub_f e2 le hv2 hle as ⟨f6, hf6, hf6'⟩
    step with mul_o f6 cd hf6 hcd as ⟨f7, hf7, hf7'⟩
    step with add_o f5 f7 hf5 hf7 as ⟨f8, hf8, hf8'⟩
    step with mul_ff z f8 hz hf8 as ⟨fl, hfl, hfl'⟩
    step with generator_inverse_o as ⟨f9, hf9, hf9'⟩
    step with sub_f x f9 hx hf9 as ⟨f10, hf10, hf10'⟩
    step with sub_f e1 e2 hv1 hv2 as ⟨f11, hf11, hf11'⟩
    step with mul_o f11 cd hf11 hcd as ⟨f12, hf12, hf12'⟩
    step with subgroup_size_o as ⟨f13, hf13, hf13'⟩
    step with mul_o f13 f12 hf13 hf12 as ⟨f14, hf14, hf14'⟩
    step with mul_ff z cn hz hcn as ⟨f15, hf15, hf15'⟩
    step with mul_ff e0 f15 hv0 hf15 as ⟨f16, hf16, hf16'⟩
    step with sub_o f14 f16 hf14 hf16 as ⟨f17, hf17, hf17'⟩
    step with mul_o f10 f17 hf10 hf17 as ⟨mid, hmid, hmid'⟩
    step with mul_ff e3 cd hv3 hcd as ⟨f18, hf18, hf18'⟩
    step with mul_ff z f18 hz hf18 as ⟨f19, hf19, hf19'⟩
    step with mul_o f13 f19 hf13 hf19 as ⟨vt, hvt, hvt'⟩
    step with sub_o mid vt hmid hvt as ⟨f20, hf20, hf20'⟩
    step with mul_od f20 dl hf20 hdl as ⟨f21, hf21, hf21'⟩
    step with add_o fl f21 hfl hf21 as ⟨df, hdf, hdf'⟩
    step with fr_is_zero df hdf as ⟨b1, hb1⟩
    have hD : fv df = optDiff (fr ev) (fv x) (fr u) (fv le) n.val := by
      have h0' : fv e0 = fr ev 0 := by rw [he0v]; rfl
      have h1' : fv e1 = fr ev 1 := by rw [he1v]; rfl
      have h2' : fv e2 = fr ev 2 := by rw [he2v]; rfl
      have h3' : fv e3 = fr ev 3 := by rw [he3v]; rfl
      have hS : Sp (fv x) (fun k => fv (u.val[k]!)) n.val = Sp (fv x) (fr u) n.val := rfl
      rw [hS] at hnum'
      unfold optDiff
      simp only [hdf', hfl', hf21', hzx, hf8', hf5', hf7', hf4', hf6', hf20', hmid', hvt', hf10',
        hf17', hf9', hf14', hf16', hf13', hf12', hf11', hf15', hf19', hf18', hcn', hcd', hf3', hdl',
        hd0', hf2', hg1', hdn', hnum', h0', h1', h2', h3', eO]
      ring
    split
    · rename_i h1'
      simp only [spec_ok]
      rw [coreOutcome, ite_eq_right hX, ite_eq_left (by rw [← hD]; exact hb1.mp h1')]
    · rename_i h1'
      simp only [spec_ok]
      rw [coreOutcome, ite_eq_right hX,
        ite_eq_right (by rw [← hD]; exact fun e => h1' (hb1.mpr e))]

end Consistency.Core
