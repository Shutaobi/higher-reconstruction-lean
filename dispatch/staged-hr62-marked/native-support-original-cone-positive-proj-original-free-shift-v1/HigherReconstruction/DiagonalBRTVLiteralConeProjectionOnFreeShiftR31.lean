import HigherReconstruction.DiagonalBRTVLiteralConeProjectionOnFreeShift31
import HigherReconstruction.DiagonalBRTVLiteralConeMarkedCokerProj31
import HigherReconstruction.DiagonalBRTVLiteralConeRPushoutMaps31

/-! The positive original native projection agrees with the
original R shift-quotient map on the actual odd free-reduction
carrier and actual R bottom map. The endpoints and the chosen
closed projection are unaltered. No categorical pushout is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeCokerProjR_onOriginalFreeShift31 (x : (s.literalShiftFreeCoh31 Q).M) :
    literalConeCokerProjR31 s Q T h hg (literalConeCokerBottomR31 s Q T h hg x) =
      literalShiftProjR31 s Q x :=
  Factor.literalConeCokerRemoveSignProj_onOriginalFreeShift31 Q T h hg x

theorem literalConeShiftProj_onOriginalFreeShiftR31 (x : (s.literalShiftFreeCoh31 Q).M) :
    literalSuspendCokerR31 s Q
      (s.onLiteralClosedCoker31 (literalConeShiftProj31 (algebraMap k (P k I)) Q T h hg)
        (literalConeCokerBottomR31 s Q T h hg x)) =
      literalShiftProjR31 s Q x :=
  (literalConeShiftProj_onCoker31 s Q T h hg (literalConeCokerBottomR31 s Q T h hg x)).trans
    (literalConeCokerProjR_onOriginalFreeShift31 s Q T h hg x)

#print axioms literalConeCokerProjR_onOriginalFreeShift31
#print axioms literalConeShiftProj_onOriginalFreeShiftR31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
