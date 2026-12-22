import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticDefectBeforeFive31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticCorrectedDefect31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisQuinticObstructionClosed31

/-! The original corrected native operator has zero defect below length
six. Below five its defect is unchanged, and at five the exact closed
obstruction of the same five letters is used for the signed correction. -/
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

theorem originalShortBasisQuintic_correctedDefect_filSix31 : Fil 6 E₊ := by
  have below (v : List (Sigma (J I))) (hv : v.length < 5) : E₊ (word v) = 0 :=
    (originalShortBasisQuintic_defectBeforeFive31 A v hv).trans
      (originalShortBasisDefect_filFive31 A v hv)
  intro w hw
  match w with
  | [] => exact below [] (by decide)
  | [a] => exact below [a] (by decide)
  | [a,d] => exact below [a,d] (by decide)
  | [a,d,e] => exact below [a,d,e] (by decide)
  | [a,d,e,f] => exact below [a,d,e,f] (by decide)
  | [a,d,e,f,y] =>
    have old := originalShortBasisQuintic_obstructionClosed_squareZero31 A a d e f y
    exact originalShortBasisQuintic_correctedDefect_zero31 A a d e f y old.1
  | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    change rest.length + 1 + 1 + 1 + 1 + 1 + 1 < 6 at hw
    omega

#print axioms originalShortBasisQuintic_correctedDefect_filSix31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
