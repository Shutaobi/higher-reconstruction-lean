import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1FixedGradeRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalWordSquareGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeRowOfFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsIntegerGrade31

/-! Same old positive B, not its negative Flat convention. Read F1 on
the exact corestriction of B squared; the conclusion does not require
the square to be a letter or to vanish. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "Z" => (HExt.model b false)
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
local notation "B" => (insertionBar g m)

theorem originalShortBasis_squareCorestrict_sectionRead31 (w : List (Sigma (J I))) :
    let j := (degree g w+1)+1
    let ξ := corestrict ((LinearMap.comp B B) (word w))
    F (BarTriangular.letter ξ) =
      Assemble.put Z (j+1) (A.s (j+1) (fun c : J I (j+1) => ξ ⟨j+1,c⟩)) := by
  let j := (degree g w+1)+1
  let ξ := corestrict ((LinearMap.comp B B) (word w))
  change F (BarTriangular.letter ξ) =
    Assemble.put Z (j+1) (A.s (j+1) (fun c : J I (j+1) => ξ ⟨j+1,c⟩))
  refine originalShortBasisF1_letter_readFixedSuspension31 A j ξ ?_
  intro a ha
  have e : g a = degree g w+2 :=
    originalWordSquare_corestrictGrade31 g B
      (originalPlusInsertion_grade_withoutSquare31 g m (originalShortBasisOps_integerGrade31 A)) w a ha
  change g a = (degree g w+1)+1
  exact e.trans (by omega)

#print axioms originalShortBasis_squareCorestrict_sectionRead31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
