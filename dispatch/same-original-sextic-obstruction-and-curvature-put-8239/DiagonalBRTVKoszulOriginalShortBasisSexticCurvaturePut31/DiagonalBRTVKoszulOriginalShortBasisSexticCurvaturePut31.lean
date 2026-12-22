import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticFirstLengthBianchi31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticSquarePrimitive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticObstructionCochain31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticPrimitiveSectionRead31

/-! The two actual native put reads meet at a single degree
in the first-length curvature identity. This is the input to the
separate projection argument, not a conclusion of closedness. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical DirectSum
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "B₊" => (insertionBar g m₊)
local notation "U₊" => (LinearMap.comp B₊ B₊)
variable (a d e f y z : Sigma (J I))
local notation "w₆" => ([a,d,e,f,y,z] : List (Sigma (J I)))
local notation "n₆" => (degree g w₆+1)

local notation "o₆" => (originalShortBasisSexticObstructionCochain31 A a d e f y z)
local notation "ξ₆" => (originalShortBasisSexticSquareCorestrict31 A a d e f y z)
local notation "v₆" => (originalShortBasisSexticSquareCoordinates31 A a d e f y z)

theorem originalShortBasisSextic_curvaturePrimitive31 :
    (X).d (E₊ (word w₆)) = -F₊ (BarTriangular.letter ξ₆) := by
  have eq := originalShortBasisSextic_firstLengthBianchi31 A a d e f y z
  exact eq.trans (congrArg (fun u : Words k (Sigma (J I)) => -F₊ u)
    (originalShortBasisSextic_squarePrimitive31 A a d e f y z))

theorem originalShortBasisSextic_curvaturePut31 :
    Assemble.d Z (Assemble.put Z (n₆+1) o₆) =
      -(Assemble.put Z ((n₆+1)+1) (A.s ((n₆+1)+1) v₆)) := by
  have eq := originalShortBasisSextic_curvaturePrimitive31 A a d e f y z
  rw [originalShortBasisSexticObstructionCochain_read31 A a d e f y z,
    originalShortBasisSextic_squareCorestrict_sectionRead31 A a d e f y z] at eq
  exact eq

#print axioms originalShortBasisSextic_curvaturePrimitive31
#print axioms originalShortBasisSextic_curvaturePut31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
