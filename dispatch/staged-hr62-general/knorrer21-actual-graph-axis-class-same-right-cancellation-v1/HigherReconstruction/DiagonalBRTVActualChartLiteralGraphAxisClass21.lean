import HigherReconstruction.DiagonalBRTVStrictCentralWalkRestriction21
import HigherReconstruction.DiagonalBRTVActualChartLiteralStrictGraphScalar21
import HigherReconstruction.DiagonalBRTVLiteralPrintedHullCoordinateWord21
import HigherReconstruction.DiagonalBRTVHochTraceMatchingGraphWords21

/-! The native supported class and the original chart axis class are
the two actual restrictions of the same strict graph cocycle. This
compares the HH class, not only the induced ordinary center. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Table.Walk (Cycle)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

theorem literalPrintedHullCoordinateWord_fromCenter21 (hb : Splits F b) (i : I) :
    literalPrintedHullCoordinateWord21 hb i =
      Cycle.fromCenter (literalPrintedHullCoordinateStrict21 hb i) :=
  Cycle.restrict_fromCenter_of_raw21 (literalPrintedHullCoordinateInclusion21 hb)
    (literalPrintedHullCoordinateInclusion_total21 hb) (literalPrintedHullCoordinateStrict21 hb i)
    (Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)) (fun _ => rfl)

#print axioms literalPrintedHullCoordinateWord_fromCenter21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open Table.Walk (Cycle)
universe u r
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartLiteralHullEntry_traceAxisClass21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) (P : Hoch.Theory.{u,u,u+1,r} k) (i : I) :
    let H := originalChartLiteralPointHull21 C
    ((P.trace (originalChartLiteralHullEntryRoute21 C hc)).result.op.run (-1))
      ((P.atCat H).cls (literalPrintedHullCoordinateWord21 C.hb i)) =
    (P.atCat C.geometry).cls (Cycle.fromCenter (C.axis i)) := by
  let q := originalChartLiteralHullEntryQE21 C hc
  let s := literalPrintedHullCoordinateStrict21 C.hb i
  let m := originalChartLiteralHullAxisGraphStrict21 C hc i
  have hL : Cycle.restrict (Hoch.left_total q.toEmbedding) (Cycle.fromCenter m) =
      Cycle.fromCenter (C.axis i) :=
    Cycle.restrict_fromCenter_of_raw21 (Table.Graph.left q.toEmbedding) (Hoch.left_total _)
      (C.axis i) m (Table.Graph.strictOfRawLegs_left21 q.toEmbedding (C.axis i) s
        (originalChartLiteralHullEntry_axisRaw21 C hc i))
  have hR : Cycle.restrict (Hoch.right_total q.toEmbedding) (Cycle.fromCenter m) =
      literalPrintedHullCoordinateWord21 C.hb i :=
    (Cycle.restrict_fromCenter_of_raw21 (Table.Graph.right q.toEmbedding) (Hoch.right_total _)
      s m (Table.Graph.strictOfRawLegs_right21 q.toEmbedding (C.axis i) s
        (originalChartLiteralHullEntry_axisRaw21 C hc i))).trans
      (literalPrintedHullCoordinateWord_fromCenter21 C.hb i).symm
  exact P.trace_forward_of_matchingWords21 q (Cycle.fromCenter m) _ _ hL hR

theorem originalChartLiteralHullEntry_sameRightAxisClass21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (P : Hoch.Theory.{u,u,u+1,r} k) (i : I) :
    let H := originalChartLiteralPointHull21 C
    let E := ((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm
    ((P.trace E).result.op.run (-1)) ((P.atCat H).cls (literalPrintedHullCoordinateWord21 C.hb i)) =
      (P.atCat C.geometry).cls (Cycle.fromCenter (C.axis i)) :=
  (P.trace_cancel_same_right21 (originalChartLiteralHullEntryRoute21 C hc) qR (-1) _).trans
    (originalChartLiteralHullEntry_traceAxisClass21 C hc P i)

#print axioms originalChartLiteralHullEntry_traceAxisClass21
#print axioms originalChartLiteralHullEntry_sameRightAxisClass21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
