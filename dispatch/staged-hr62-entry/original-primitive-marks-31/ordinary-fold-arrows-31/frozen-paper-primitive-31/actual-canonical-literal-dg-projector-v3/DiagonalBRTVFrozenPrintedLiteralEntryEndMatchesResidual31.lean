import HigherReconstruction.DiagonalBRTVFrozenPrintedResidualModelToLiteralEnd31
import HigherReconstruction.HHBarCharHExtConclude

/-! Downstream of an actual dg zigzag on the two literal printed
primitives, the original residual count/parity comparison applies to
the *same* normalized models on both sides. This does not construct
the cross-chart dg zigzag. -/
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


universe w
variable {I' : Type u} [Fintype I'] [DecidableEq I'] {D' : Type w} [Fintype D']
variable (B : Split k I' D')

theorem frozenPrintedLiteralEntryEnd_matchesResidual31
    (sqA : A.normalized.o.isSome = true → ∃ a : k, a*a = -1)
    (sqB : B.normalized.o.isSome = true → ∃ a : k, a*a = -1)
    (z : Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B)) :
    HExt.Match A.normalized.cols A.normalized.y A.normalized.w A.normalized.o
      B.normalized.cols B.normalized.y B.normalized.w B.normalized.o :=
  HExt.from_residual A.normalized.shape B.normalized.shape
    ((frozenPrintedResidualModelToLiteralEnd31 A sqA).trans
      (z.trans (frozenPrintedResidualModelToLiteralEnd31 B sqB).symm))

#print axioms frozenPrintedLiteralEntryEnd_matchesResidual31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
