import HigherReconstruction.DiagonalBRTVLiteralStandardClosedPositiveCokerR21
import HigherReconstruction.DiagonalBRTVLiteralStandardClosedCokerPushoutR21
import HigherReconstruction.DiagonalBRTVLiteralConeProjectionOnFreeShiftR31
import HigherReconstruction.DiagonalBRTVLiteralSignedShiftShortExactFreeR21

/-! The same positive native Coker projection agrees on the actual
free middle leg with the exact signed suspension quotient. The
single sign-removal equivalence is the one already attached to Q. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) {Q T : Z2.Label F}
private abbrev literalStandardClosedPositiveFreeTable21 (F : P k I) :
    Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "φ₀" => (algebraMap k (P k I))
local notation "ℒ" => literalStandardClosedPositiveFreeTable21 F
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalStandardClosedPositive_onFreeLegR21
    (a : (ℒ).ZMap Q T 0) (z : (s.literalShiftFreeCoh31 Q.down).M) :
    s.onLiteralClosedCoker31 (literalStandardClosedPositiveCycle21 φ₀ a)
      (literalStandardClosedCokerBottomR21 s a z) =
        literalSignedShiftQuotientR21 s Q.down z := by
  let e := s.literalSuspendCokerR31 Q.down
  apply e.injective
  calc
    _ = literalConeCokerProjR31 s Q.down T.down
          (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a)
          (literalStandardClosedCokerBottomR21 s a z) :=
      literalStandardClosedPositive_onCokerR21 s a _
    _ = literalShiftProjR31 s Q.down z :=
      literalConeCokerProjR_onOriginalFreeShift31 s Q.down T.down
        (literalClosedMatrix_mem21 φ₀ a) (literalClosedMatrix_comm21 φ₀ a) z
    _ = e (literalSignedShiftQuotientR21 s Q.down z) :=
      (e.apply_symm_apply (literalShiftProjR31 s Q.down z)).symm

#print axioms literalStandardClosedPositive_onFreeLegR21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
