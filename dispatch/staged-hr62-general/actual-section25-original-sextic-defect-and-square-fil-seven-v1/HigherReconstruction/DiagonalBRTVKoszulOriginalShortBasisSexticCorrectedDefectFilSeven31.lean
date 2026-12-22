import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisThroughSixDefectBeforeSix31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisSexticCorrectedDefect31

/-! The two checked defects of exactly the same installed operators:
unchanged below six and signed SDR cancellation at six. -/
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
local notation "X" => (_root_.HigherReconstruction.PointRecovery.Morita.Assemble.dg (HExt.model b false))
local notation "g" => (susp (J I))
local notation "m₊₊" => (originalShortBasisOpsThroughSix31 A)
local notation "F₊₊" => (originalShortBasisWordMapThroughSix31 A)
local notation "E₊₊" => (originalPlusTransferDefect31 X g m₊₊ F₊₊)

theorem originalShortBasisSextic_correctedDefect_filSeven31 : Fil 7 E₊₊ := by
  intro w hw
  match w with
  | [] => exact originalShortBasisThroughSix_defectFilSix31 A [] (by simp)
  | [a] => exact originalShortBasisThroughSix_defectFilSix31 A [a] (by simp)
  | [a,d] => exact originalShortBasisThroughSix_defectFilSix31 A [a,d] (by simp)
  | [a,d,e] => exact originalShortBasisThroughSix_defectFilSix31 A [a,d,e] (by simp)
  | [a,d,e,f] => exact originalShortBasisThroughSix_defectFilSix31 A [a,d,e,f] (by simp)
  | [a,d,e,f,y] => exact originalShortBasisThroughSix_defectFilSix31 A [a,d,e,f,y] (by simp)
  | [a,d,e,f,y,z] => exact originalShortBasisSextic_correctedDefect_zero31 A a d e f y z
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    change rest.length + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 7 at hw
    omega

#print axioms originalShortBasisSextic_correctedDefect_filSeven31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
