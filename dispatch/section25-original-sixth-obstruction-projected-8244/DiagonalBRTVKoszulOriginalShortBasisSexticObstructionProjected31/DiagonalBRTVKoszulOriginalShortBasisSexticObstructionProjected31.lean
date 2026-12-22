import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticCurvaturePut31
import HigherReconstruction.DiagonalBRTVKoszulOriginalSameGradeObstructionProjection31

/-! Project the signed curvature of the original six letters on the
same native Koszul component. The already checked projection sends the
negative section to the negative coefficient, so both vanish. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "g" => (susp (J I))
variable (a d e f y z : Sigma (J I))
local notation "w₆" => ([a,d,e,f,y,z] : List (Sigma (J I)))
local notation "n₆" => (degree g w₆+1)
local notation "o₆" => (originalShortBasisSexticObstructionCochain31 A a d e f y z)
local notation "v₆" => (originalShortBasisSexticSquareCoordinates31 A a d e f y z)

theorem originalShortBasisSextic_obstructionProjected31 :
    (Z).c.d (n₆+1) o₆ = 0 ∧ v₆ = 0 :=
  originalKoszulObstruction_projectCurvature31 A (n₆+1) o₆ v₆
    (originalShortBasisSextic_curvaturePut31 A a d e f y z)

#print axioms originalShortBasisSextic_obstructionProjected31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
