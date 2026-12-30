import FieldProof.ClaimsPairing
import FieldProof.TopOutline
/-! The `fold` field of `TopOutline.Stages`, for any relation between the parsed proofs that gives
`Parser.CoreOut` and `Parser.RefOut` of the same limbs. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace TopOutline

theorem foldOut_dev (a : core.result.Result Bool ultrahonk_core.proof.ProofError) :
    foldOut a = refOut (Fold.devOut a) := by
  rcases a with (_ | _) | e
  · rfl
  · rfl
  · cases e <;> rfl

/-- The pairing fold, from two logs. -/
theorem fold_field (ProofRel : Bool → Usize → Slice U8 → CP → RP → Prop)
    (hrel : ∀ zk n pf cp rp, ProofRel zk n pf cp rp →
      ∃ L, Parser.CoreOut zk n.val pf.val L cp ∧ Parser.RefOut zk n.val pf.val L rp) :
    ∀ (l1 l2 : HL), SameLog l1 l2 → ∀ (B : ℕ), Small l1 B → B ≤ 10000 →
    ∀ zk n pf cp rp, ProofRel zk n pf cp rp → ∀ p0 p1 : Pt,
    ultrahonk_core.pairing.fold_and_check_pairing HI l1 cp.pairing_point_object p0 p1
      ⦃ a ours =>
      reference_pairing.fold_and_check_pairing l2 rp.pairing_point_object p0 p1 ⦃ b theirs =>
        SameLog ours theirs ∧ ours.hints = l1.hints ∧
        (∃ C, ours.calls.val = l1.calls.val ++ C ∧ theirs.calls.val = l2.calls.val ++ C) ∧
        foldOut a = refOut b ⦄ ⦄ := by
  intro l1 l2 hl B hS hB zk n pf cp rp hp p0 p1
  obtain ⟨L, ⟨_, _, hc, _⟩, ⟨_, _, hr, _⟩⟩ := hrel zk n pf cp rp hp
  obtain ⟨s1, -, s3, s4, s5⟩ := hS
  apply spec_mono (Fold.fold_stage l1 l2 hl cp.pairing_point_object (fun k hk => (hc k hk).1)
    rp.pairing_point_object (fun k hk => ⟨(hr k hk).1, (hr k hk).2.trans (hc k hk).2.symm⟩)
    p0 p1 (Fold.room_of_small l1 hB s1 s3 s4 s5))
  rintro ⟨a, ours⟩ h
  apply spec_mono h
  rintro ⟨b, theirs⟩ ⟨h1, h2, -, h4, rfl, -⟩
  exact ⟨h1, h2, h4, foldOut_dev a⟩

/-- `fold_field` has the type of the outline's field. -/
example (S : Stages) (hrel : ∀ zk n pf cp rp, S.ProofRel zk n pf cp rp →
    ∃ L, Parser.CoreOut zk n.val pf.val L cp ∧ Parser.RefOut zk n.val pf.val L rp) : Stages :=
  { S with fold := fold_field S.ProofRel hrel }

end TopOutline
