import FieldProof.SumcheckStage
import FieldProof.ParserCoreLoad
import FieldProof.ParserRefLoad
/-! The sumcheck stage on what the earlier stages leave: two parsed proofs of the same bytes, two
transcripts of the same challenges, and equal public-input deltas. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Sumcheck.Stage

open Sumcheck.Loop
open Claims (U4)
open Rel (RV)
open Rel.Core (FV)
open Tx (CoreT RefT)
open Parser (CoreOut RefOut L8)

/-- Two values of one field element. -/
theorem same_fr {a : A9} {b : U4} {x : F} (ha : FV a x) (hb : RV b x) : SameFr a b :=
  ⟨ha.1, by rw [ha.2]; exact hb⟩

/-- What the parser, transcript and delta stages leave is what `sumcheck_stage` needs. -/
theorem same_ins (zk : Bool) (n : ℕ) (pf : List U8) (L : L8) (cp : Parser.CP) (rp : Parser.RP)
    (hc : CoreOut zk n pf L cp) (hr : RefOut zk n pf L rp) (D : Slice (Array U8 32#usize))
    (m : ℕ) (tp : Full.Tp) (tp' : reference_transcript.Transcript) (ht : CoreT D zk m tp)
    (ht' : RefT D zk m tp') (d : A9) (d' : U4) (x : F) (hd : FV d x) (hd' : RV d' x) :
    SameIns cp { tp with rel_params := { tp.rel_params with public_inputs_delta := d } } rp
      { tp' with rel_params := { tp'.rel_params with public_inputs_delta := d' } } := by
  obtain ⟨ex, cz, -, cw, crows, ce, clib, -⟩ := hc
  obtain ⟨ex', rz, -, rw', rrows, re, rlib, -⟩ := hr
  obtain ⟨-, -, -, -, -, -, -, -, cls⟩ := cw
  obtain ⟨-, -, -, -, -, -, -, -, rls⟩ := rw'
  obtain ⟨c0, c1, c2, c3, -, cal, cg, cl, cu, -⟩ := ht
  obtain ⟨r0, r1, r2, r3, ral, rg, rl, ru, -⟩ := ht'
  refine ⟨fun i hi k hk => ⟨(crows i hi k hk).1, ?_⟩, fun k hk => same_fr (ce k hk) (re k hk),
    fun i hi => same_fr (cu i hi) (ru i hi), fun i hi => same_fr (cg i hi) (rg i hi),
    fun k hk => same_fr (cal k hk) (ral k hk), same_fr c0 r0, same_fr c1 r1, same_fr c2 r2,
    same_fr c3 r3, same_fr hd hd', ?_⟩
  · have h := (crows i hi k hk).2
    unfold Parser.rc at h
    rw [h]; exact rrows i hi k hk
  · unfold SameLibra
    dsimp only
    rw [cz, rz]
    cases zk
    · rcases hc : tp.libra_challenge with _ | c <;> rcases hr : tp'.libra_challenge with _ | c' <;>
        rw [hc] at cl <;> rw [hr] at rl <;> simp_all
    · rcases hc : tp.libra_challenge with _ | c <;> rcases hr : tp'.libra_challenge with _ | c' <;>
        rw [hc] at cl <;> rw [hr] at rl
      · exact absurd cl (by simp)
      · exact absurd cl (by simp)
      · exact absurd rl (by simp)
      · obtain ⟨-, -, hv, hs⟩ := cls rfl
        exact ⟨⟨hv, by rw [pv, hs]; exact (rls rfl).2.2⟩,
          same_fr (clib rfl).2.1 (rlib rfl).2.1, same_fr cl.2 rl.2⟩

/-- The sumcheck stage in the shape of the whole-verifier theorem: with the outputs of the
parser, transcript and delta stages, both sides give the same verdict. -/
theorem sumcheck_stage_of (zk : Bool) (n : Usize) (pf : List U8) (L : L8) (cp : Parser.CP)
    (rp : Parser.RP) (hc : CoreOut zk n.val pf L cp) (hr : RefOut zk n.val pf L rp)
    (D : Slice (Array U8 32#usize)) (tp : Full.Tp) (tp' : reference_transcript.Transcript)
    (ht : CoreT D zk n.val tp) (ht' : RefT D zk n.val tp') (d : A9) (d' : U4) (x : F)
    (hd : FV d x) (hd' : RV d' x) (vk : reference_shplemini.VerificationKey)
    (hn : n.val = vk.log_circuit_size.val) :
    ultrahonk_core.verify.sumcheck cp
        { tp with rel_params := { tp.rel_params with public_inputs_delta := d } } n ⦃ a =>
      reference_sumcheck.verify_sumcheck rp
        { tp' with rel_params := { tp'.rel_params with public_inputs_delta := d' } } vk ⦃ b =>
        SameVerdict a b ⦄ ⦄ :=
  sumcheck_stage _ _ _ _ vk n hn
    (same_ins zk n.val pf L cp rp hc hr D n.val tp tp' ht ht' d d' x hd hd')

end Sumcheck.Stage
