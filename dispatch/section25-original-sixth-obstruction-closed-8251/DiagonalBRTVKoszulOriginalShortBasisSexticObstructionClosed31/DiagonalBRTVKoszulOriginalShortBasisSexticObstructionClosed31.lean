import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticObstructionProjected31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticSquarePrimitive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1ThroughFive31

/-! Close the original six-letter obstruction. The zero coefficient
kills the same primitive via the actual F+ section on that grade.
This is a statement at length six, not the next corrected transfer. -/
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
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "B₊" => (insertionBar g m₊)
local notation "U₊" => (LinearMap.comp B₊ B₊)
local notation "ξ₆" => (originalShortBasisSexticSquareCorestrict31 A a d e f y z)

theorem originalShortBasisSextic_obstructionClosed_squareZero31 :
    (Z).c.d (n₆+1) o₆ = 0 ∧ U₊ (word w₆) = 0 := by
  obtain ⟨closed, vZero⟩ := originalShortBasisSextic_obstructionProjected31 A a d e f y z
  have sectionRead := originalShortBasisSextic_squareCorestrict_sectionRead31 A a d e f y z
  have imageZero : F₊ (BarTriangular.letter ξ₆) = 0 := by
    simpa only [vZero, map_zero] using sectionRead
  have ξZero : ξ₆ = 0 :=
    originalShortBasisF1ThroughFive_letter_killFixedSuspension31 A (n₆+1) ξ₆
      (originalShortBasisSextic_squareCorestrict_grade31 A a d e f y z) imageZero
  have primitive : U₊ (word w₆) = BarTriangular.letter ξ₆ :=
    originalShortBasisSextic_squarePrimitive31 A a d e f y z
  exact ⟨closed, by rw [primitive, ξZero, map_zero]⟩

theorem originalShortBasisSextic_nativeDefectClosed31 : (X).d (E₊ (word w₆)) = 0 := by
  rw [originalShortBasisSexticObstructionCochain_read31 A a d e f y z]
  change Assemble.d Z (Assemble.put Z (n₆+1) o₆) = 0
  rw [Assemble.d_put, (originalShortBasisSextic_obstructionProjected31 A a d e f y z).1, map_zero]

#print axioms originalShortBasisSextic_obstructionClosed_squareZero31
#print axioms originalShortBasisSextic_nativeDefectClosed31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
