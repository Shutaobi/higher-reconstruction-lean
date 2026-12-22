import HigherReconstruction.DiagonalBRTVOriginalChartLiteralSelectedProbeMarkedEnd21
import HigherReconstruction.DiagonalBRTVChartSameTwistSupportRoute21
import HigherReconstruction.DiagonalBRTVMarkedRouteYonedaEndZigzag21

/-! The two actual given carries from the selected §2.5 witness lead
from the same original whole twist to the same literal whole image.
The printed right point is the separate colour of the explicit Stitch. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalDGA PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']

theorem selectedOriginalTwistMarkedLiteralEnd21
    (A : Split k I D) (B : Split k J D')
    (hc : Table.Karoubi.closed (free B.normalized.chart.F).dg)
    (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
    (W : Potential k A.normalized.T) (V : B.normalized.chart.geometry.Obj)
    {S : Category.{u,u,u+1} k}
    (qR : Route (Chart.originalChartLiteralPointHull21 B.normalized.chart) S)
    (Z : (Chart.originalChartLiteralPointHull21 B.normalized.chart).Obj)
    (hGV : G.carries (Singularity.originalChartTwistLabel21 (A:=A) W) V)
    (hE : (((Chart.originalChartLiteralHullEntryRoute21 B.normalized.chart hc).trans qR).trans
        qR.symm).carries V Z) :
    Zigzag (A.normalized.chart.geometry.dg.atLabel
      (Singularity.originalChartTwistLabel21 (A:=A) W))
      ((ordinary B.normalized.chart.F).model.dg.atLabel Z.val) :=
  (G.givenCarries_endZigzag21 hGV).trans
    (Chart.originalChartLiteralSelectedProbeEndZigzag21 B.normalized.chart hc qR V Z hE)

#print axioms selectedOriginalTwistMarkedLiteralEnd21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
