import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsThroughFiveIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1ThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalWordSquareGrade31

/-! Read the actual F+ section on the fixed integer grade of the
corestriction of the corrected source square at the same six letters.
The square need not itself be a letter for this grade calculation. -/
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

def originalShortBasisSexticSquareCorestrict31 : Letters k (Sigma (J I)) :=
  corestrict (U₊ (word w₆))

local notation "ξ₆" => (originalShortBasisSexticSquareCorestrict31 A a d e f y z)

def originalShortBasisSexticSquareCoordinates31 : J I ((n₆+1)+1) → k :=
  fun c => ξ₆ ⟨(n₆+1)+1,c⟩

theorem originalShortBasisSextic_squareCorestrict_grade31
    (c : Sigma (J I)) (hc : c ∈ (ξ₆).support) : g c = n₆+1 := by
  have e : g c = degree g w₆+2 :=
    originalWordSquare_corestrictGrade31 g B₊ (originalShortBasisInsertionThroughFive_grade31 A)
      w₆ c hc
  exact e.trans (by omega)

theorem originalShortBasisSextic_squareCorestrict_sectionRead31 :
    F₊ (BarTriangular.letter ξ₆) = Assemble.put Z ((n₆+1)+1)
      (A.s ((n₆+1)+1) (originalShortBasisSexticSquareCoordinates31 A a d e f y z)) :=
  originalShortBasisF1ThroughFive_letter_readFixedSuspension31 A (n₆+1) ξ₆
    (originalShortBasisSextic_squareCorestrict_grade31 A a d e f y z)

#print axioms originalShortBasisSexticSquareCorestrict31
#print axioms originalShortBasisSexticSquareCoordinates31
#print axioms originalShortBasisSextic_squareCorestrict_grade31
#print axioms originalShortBasisSextic_squareCorestrict_sectionRead31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
