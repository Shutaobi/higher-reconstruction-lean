import HigherReconstruction.DiagonalBRTVLiteralSuspendCoker31
import HigherReconstruction.DiagonalBRTVLiteralShiftCoh31

/-! Descend the exact original suspended Coker comparison on
this same R. Its quotient read is the actual original odd matrix
Coker quotient with the unchanged output sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSuspendCokerR31 :
    (s.entryCok (Factor.literalSuspendFactor31 Q)).M ≃ₗ[R] (s.literalShiftCokCoh31 Q).M :=
  LinearEquiv.ofBijective
    (s.descendMap (Factor.literalSuspendFactor31 Q).killed (Factor.literalShiftCok_killed31 Q)
      (Factor.literalSuspendCoker31 Q).toLinearMap)
    (Factor.literalSuspendCoker31 Q).bijective

theorem literalSuspendCokerR_mk31 (x : (Factor.literalSuspendFactor31 Q).size.part (P k I) 0) :
    literalSuspendCokerR31 s Q ((LinearMap.range (Factor.literalSuspendFactor31 Q).d₁).mkQ x) =
      (LinearMap.range Q.d₀).mkQ (Factor.literalSuspendPart31 Q 0 (-1) (by decide) x) :=
  Factor.literalSuspendCoker_mk31 Q x

#print axioms literalSuspendCokerR31
#print axioms literalSuspendCokerR_mk31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
