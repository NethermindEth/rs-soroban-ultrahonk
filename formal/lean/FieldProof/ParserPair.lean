import FieldProof.ParserCore
/-! The model of the pairing-point object, and the specs of its checks in
`ultrahonk_core::proof`: the limb widths, the two points and their infinity count. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Parser

open Tx (seg get_set_ne get_set_eq)
open Rel.Core (FV)

/-- The bytes of the point at infinity. -/
def Z64 : List U8 := List.replicate 64 0#u8

/-- `HostLog`'s `Curve::is_infinity`: the point's bytes are zero. -/
theorem host_inf_spec (h : host_log.HostLog) (p : host_log.Bytes64) :
    HC.is_infinity h p ⦃ b => (b = true ↔ p.val = Z64) ⦄ := by
  show host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.is_infinity h p ⦃ _ ⦄
  unfold host_log.HostLog.Insts.Ultrahonk_coreProofCurveBytes64.is_infinity
  apply spec_mono (same_point_spec p _)
  intro b hb
  rw [hb]; simp [Z64, Array.repeat]

end Parser
