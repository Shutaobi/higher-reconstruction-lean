import HigherReconstruction.DiagonalBRTVFrozenPrintedCornerToLiteralEntryEnd31
import HigherReconstruction.HHBarCharHExtBridge

/-! The exact residual Koszul/Clifford model maps to a dg zigzag ending
at the *actual* literal printed primitive. Its branch is the original
normalized layout; the only odd-branch hypothesis is the published
square-root choice, not a supplied model comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual
open PointRecovery PointRecovery.Morita Characteristic.Upper
open Axis.MatrixBar.FirstJet
universe u v
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {D : Type v} [Fintype D] (A : Split k I D)
set_option maxHeartbeats 850000
set_option maxRecDepth 4700
set_option synthInstance.maxHeartbeats 155000
local notation "Pₚ" => (frozenPrintedPrimitiveMF31 A)
local notation "K₀" => (point A.normalized.chart.hb)
local notation "Lₚ" => (frozenPrintedPartLabel31 A)
local notation "Lₖ" => (frozenPrintedWholeLabel31 A)
local notation "Tₘ" => (canonicalSigmaPrintedInputTable31 A)


theorem frozenPrintedResidualModelToLiteralEnd31
    (sq : A.normalized.o.isSome = true → ∃ a : k, a*a = -1) :
    Zigzag (HExt.model A.normalized.reduced A.normalized.o.isSome)
      (frozenPrintedLiteralEntryEnd31 A) :=
  (A.normalized.layout.modelCorner sq A.normalized.chart.ad).trans
    (Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 A)
      (frozenPrintedCornerToLiteralEntryEnd_quasi31 A))

#print axioms frozenPrintedResidualModelToLiteralEnd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
