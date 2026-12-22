import HigherReconstruction.DiagonalBRTVKoszulOriginalNativeRowOfFlat31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisOpsIntegerGrade31
import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisWordWeight31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31

/-! Same-word integer-grade reflection for the fixed original cutoff.
The Flat expression uses the printed minus convention; the resulting
defect is computed on the identical native positive insertion. -/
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
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)

theorem originalShortBasisDefect_ofFlat31 (w : List (Sigma (J I)))
    (h : weigh G (insertionBar g (-m) (word w)) =
      -(Square.diff b (G w) + HigherReconstruction.ContactDescent.Small.quadratic g G w)) :
    E (word w) = 0 := by
  have row : F (insertionBar g m (word w)) =
      (X).d (F (word w)) + HHBarMap.DGSide.quadratic g F (word w) :=
    originalPlusNative_row_ofFlat31 (b:=b) g m (originalShortBasisOps_integerGrade31 A) F G
      (originalShortBasisWordMap_weight31 A) (originalShortBasisWordMap_flat31 A) w h
  change (X).d (F (word w)) + HHBarMap.DGSide.quadratic g F (word w) -
    F (insertionBar g m (word w)) = 0
  exact sub_eq_zero.mpr row.symm

#print axioms originalShortBasisDefect_ofFlat31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
