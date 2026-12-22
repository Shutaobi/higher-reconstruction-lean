import HigherReconstruction.DiagonalBRTVFrozenPrintedCornerToLiteralEntryEnd31
import HigherReconstruction.DiagonalPolarUniform

/-! The frozen Proposition 2.5 comparison on one genuine supported
cross-chart route, applied to the same printed corners and the same
actual Hochschild trace. Both ends are then sent along their checked
literal MF dg quasi-isomorphisms. No compatibility of arbitrary old
BRTV models or equality between arbitrary projector images is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
open CategoryTheory FormalDiagonalHessian MvPowerSeries DiagonalDGA
open Axis.Residual
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch Characteristic.Upper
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


theorem frozenPrintedCornersAcrossChartRoute31 (H : Hoch.Uniform.{u,u} k)
    (G : Route A.normalized.chart.geometry B.normalized.chart.geometry) :
    Zigzag (A.normalized.blocks.frozenP031 A.normalized.chart.ad).algebra
      (B.normalized.blocks.frozenP031 B.normalized.chart.ad).algebra :=
  A.normalized.chart.proposition25_keller B.normalized.chart A.normalized.blocks
    B.normalized.blocks A.normalized.normal B.normalized.normal G
    (A.normalized.chart.rawOf H).keller (B.normalized.chart.rawOf H).keller
    (H.panels.large.trace G)

theorem frozenPrintedLiteralEntryEndsAcrossChartRoute31 (H : Hoch.Uniform.{u,u} k)
    (G : Route A.normalized.chart.geometry B.normalized.chart.geometry) :
    Zigzag (frozenPrintedLiteralEntryEnd31 A) (frozenPrintedLiteralEntryEnd31 B) :=
  let a := Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 A)
    (frozenPrintedCornerToLiteralEntryEnd_quasi31 A)
  let b := Zigzag.right (frozenPrintedCornerToLiteralEntryEnd31 B)
    (frozenPrintedCornerToLiteralEntryEnd_quasi31 B)
  a.symm.trans ((frozenPrintedCornersAcrossChartRoute31 A B H G).trans b)

#print axioms frozenPrintedCornersAcrossChartRoute31
#print axioms frozenPrintedLiteralEntryEndsAcrossChartRoute31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Source.Raw
end
