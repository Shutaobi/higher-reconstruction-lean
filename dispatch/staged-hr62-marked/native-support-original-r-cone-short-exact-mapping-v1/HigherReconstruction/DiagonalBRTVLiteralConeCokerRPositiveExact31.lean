import HigherReconstruction.DiagonalBRTVLiteralConeRPushoutMaps31
import HigherReconstruction.DiagonalBRTVLiteralConeCokerProjectionExact31

/-! Transfer the already proved positive ambient Coker
surjectivity and middle exactness to the unchanged original
R-linear inclusion and projection. No replacement of the
descended modules and no appeal to a derived category is made. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery.Morita
open PointRecovery.Morita.Z2
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] {F : P k I}
variable (s : Fibre k R F) (Q T : Z2.Factor (P k I) F)
variable {g : Matrix T.size.idx Q.size.idx (P k I)}
  (h : g ∈ Q.size.entries T.size (P k I) 0) (hg : T.D*g=g*Q.D)
local notation "C₀" => Factor.literalConeFactor31 Q T g h hg
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem literalConeCokerProjR_positive_surjective31 :
    Function.Surjective (literalConeCokerProjR31 s Q T h hg) :=
  Factor.literalConeCokerProjPositive_surjective31 Q T h hg

theorem literalConeCokerR_positive_middleExact31 (x : (s.entryCok (C₀)).M) :
    literalConeCokerProjR31 s Q T h hg x = 0 ↔
      ∃ y, literalConeCokerInclR31 s Q T h hg y = x :=
  Factor.literalConeCokerProjPositive_exact31 Q T h hg x

#print axioms literalConeCokerProjR_positive_surjective31
#print axioms literalConeCokerR_positive_middleExact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
