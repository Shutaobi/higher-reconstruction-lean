import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectEmptyUnary31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectBinaryCubic31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisDefectQuartic31

/-! Actual same-operator Fil 5 E, i.e. lengths strictly less than five.
There is deliberately no claim or hypothesis on words of length five. -/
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
local notation "X" => (Assemble.dg (HExt.model b false))
local notation "F" => (originalShortBasisWordMapThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "g" => (susp (J I))
local notation "E" => (originalPlusTransferDefect31 X g m F)

theorem originalShortBasisDefect_filFive31 : Fil 5 E := by
  intro w h
  match w with
  | [] => exact originalShortBasisDefect_empty31 A
  | [a] => exact originalShortBasisDefect_unary31 A a
  | [a,d] => exact originalShortBasisDefect_binary31 A a d
  | [a,d,e] => exact originalShortBasisDefect_ternary31 A a d e
  | [a,d,e,f] => exact originalShortBasisDefect_quartic31 A a d e f
  | _ :: _ :: _ :: _ :: _ :: rest =>
    change rest.length + 1 + 1 + 1 + 1 + 1 < 5 at h
    omega

#print axioms originalShortBasisDefect_filFive31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
