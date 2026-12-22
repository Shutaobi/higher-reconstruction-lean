import HigherReconstruction.DiagonalBRTVOriginalLiteralCokerLift31
import HigherReconstruction.DiagonalBRTVAffine

/-! Exact R-linear arrow lift on the two given literal cokernels. No Fold or K-quotient dependency. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) {Q T : Z2.Label F}
set_option maxHeartbeats 750000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000
private abbrev actualCokerLiteralTable31 (F : P k I) := (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => actualCokerLiteralTable31 F

def literalActualCokerArrowLift31 (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) : (ℒ).ZMap Q T 0 :=
  (s.originalLiteralCoker_lift31 a.nonzerodivisor f).choose

theorem literalActualCokerArrowLift31_coker (a : Affine F)
    (f : (s.entryCok Q.down).M →ₗ[R] (s.entryCok T.down).M) :
    s.onLiteralClosedCoker31 (s.literalActualCokerArrowLift31 a f) = f :=
  (s.originalLiteralCoker_lift31 a.nonzerodivisor f).choose_spec

#print axioms literalActualCokerArrowLift31
#print axioms literalActualCokerArrowLift31_coker
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
