import HigherReconstruction.DiagonalBRTVFrozenPrintedP0FoldEntry31
import HigherReconstruction.DiagonalBRTVActualLiteralTwoTermPsi31

/-! Construction 2.52's actual folded d+h on the two literal closed
matrices underlying the manuscript's printed split, not on a replacement
matrix representative. The theorem is upstream of the old Orlov route. -/

noncomputable section
universe u v
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open FormalDiagonalHessian MvPowerSeries
open PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D]
set_option maxHeartbeats 750000
set_option maxRecDepth 4300

theorem frozenPrintedPsiInc31 (A : Split k I D) :
    (twoTermPsiChart31 (frozenPrintedWholeLabel31 A)).toLinearMap.comp
        (twoTermPsiMap31 (frozenPrintedEntryInc31 A)) =
      (twoTermLiteralParityMap31 (frozenPrintedEntryInc31 A)).comp
        (twoTermPsiChart31 (frozenPrintedPartLabel31 A)).toLinearMap :=
  twoTermPsiMap31_read_linear (frozenPrintedEntryInc31 A)

theorem frozenPrintedPsiRet31 (A : Split k I D) :
    (twoTermPsiChart31 (frozenPrintedPartLabel31 A)).toLinearMap.comp
        (twoTermPsiMap31 (frozenPrintedEntryRet31 A)) =
      (twoTermLiteralParityMap31 (frozenPrintedEntryRet31 A)).comp
        (twoTermPsiChart31 (frozenPrintedWholeLabel31 A)).toLinearMap :=
  twoTermPsiMap31_read_linear (frozenPrintedEntryRet31 A)

#print axioms frozenPrintedPsiInc31
#print axioms frozenPrintedPsiRet31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
