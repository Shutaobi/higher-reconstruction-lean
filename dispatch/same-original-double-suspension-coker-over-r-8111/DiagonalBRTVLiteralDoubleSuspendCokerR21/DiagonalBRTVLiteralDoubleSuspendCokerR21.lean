import HigherReconstruction.DiagonalBRTVLiteralDoubleSuspendCokerOverP21
import HigherReconstruction.DiagonalBRTVEntryCok

/-! Double suspension returns the actual original Coker by a
linear equivalence over the very same quotient R. Descend the
coordinate-identical ambient map along the original Fibre, not
along a different stabilization or Coker model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open PointRecovery.Morita.Z2

universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F)
local notation "S₁" => (Factor.literalSuspendFactor31 Q)
local notation "S₂" => (Factor.literalSuspendFactor31 (Factor.literalSuspendFactor31 Q))
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalDoubleSuspendCokerR21 :
    (s.entryCok (S₂)).M ≃ₗ[R] (s.entryCok Q).M :=
  LinearEquiv.ofBijective
    (s.descendMap (S₂).killed Q.killed (Factor.literalDoubleSuspendCokerOverP21 Q).toLinearMap)
    (Factor.literalDoubleSuspendCokerOverP21 Q).bijective

theorem literalDoubleSuspendCokerR_mk21 (x : (S₂).size.part (P k I) 0) :
    literalDoubleSuspendCokerR21 s Q ((LinearMap.range (S₂).d₁).mkQ x) =
      (LinearMap.range Q.d₁).mkQ (Factor.literalSuspendPart31 Q (-1) 0 (by decide)
        (Factor.literalSuspendPart31 (S₁) 0 (-1) (by decide) x)) :=
  Factor.literalDoubleSuspendCokerOverP_mk21 Q x

#print axioms literalDoubleSuspendCokerR21
#print axioms literalDoubleSuspendCokerR_mk21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
