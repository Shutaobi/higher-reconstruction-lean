import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticCorrectedDefectFilSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsThroughFiveIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisF1ThroughFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordMapThroughFiveWeight31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferFirstLength31

/-! The length-six comparison for the actual corrected original
transfer. Its inputs have the same Koszul complex and labelled word;
no current defect closure or square vanishing is assumed. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.BarCoderivation HigherReconstruction.BarDesuspension
open HigherReconstruction.HHBarMap
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊" => (originalShortBasisOpsThroughFive31 A)
local notation "F₊" => (originalShortBasisWordMapThroughFive31 A)
local notation "E₊" => (originalPlusTransferDefect31 X g m₊ F₊)
local notation "B₊" => (insertionBar g m₊)
local notation "U₊" => (LinearMap.comp B₊ B₊)
variable (a d e f y z : Sigma (J I))
local notation "w₆" => ([a,d,e,f,y,z] : List (Sigma (J I)))

theorem originalShortBasisSextic_firstLengthBianchi31 :
    (X).d (E₊ (word w₆)) = -F₊ (U₊ (word w₆)) := by
  have hShort : Fil (List.length w₆) E₊ := by
    change Fil 6 E₊
    exact originalShortBasisQuintic_correctedDefect_filSix31 A
  exact originalPlusTransfer_firstLength31 X g m₊ F₊
    (originalShortBasisOpsThroughFive_parity31 A)
    (originalShortBasisWordMapThroughFive_weight31 A)
    (originalShortBasisOpsThroughFive_unaryZero31 A)
    (originalShortBasisWordMapThroughFive_empty31 A) w₆ hShort

#print axioms originalShortBasisSextic_firstLengthBianchi31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
