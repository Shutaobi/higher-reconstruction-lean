import HigherReconstruction.DiagonalBRTVOriginalChartLiteralSelectedProbePairMatch21
import HigherReconstruction.DiagonalEnhancementCone

/-! The actual forward entry and the Stitch with the selected two-colour
Match give a dg comparison of the whole probe with its literal image.
The printed point is the other colour of this same comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalDGA PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

abbrev originalChartSelectedProbePairEntryArrow21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg) (V : C.geometry.Obj) :
    let H := originalChartLiteralPointHull21 C
    let q := originalChartLiteralHullEntryQE21 C hc
    let X := originalChartSelectedProbePair21 C V
    (C.geometry.dg.full X).Arrow (H.dg.full (q.obj ∘ X)) :=
  (originalChartLiteralHullEntryQE21 C hc).toEmbedding.arrow.restrict
    (originalChartSelectedProbePair21 C V)

theorem originalChartLiteralSelectedProbeMarkedPath21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z) :
    (C.geometry.dg.full (originalChartSelectedProbePair21 C V)).Path
      ((originalChartLiteralPointHull21 C).dg.full (originalLiteralSelectedProbePair21 C Z)) :=
  (Table.Path.right (originalChartSelectedProbePairEntryArrow21 C hc V)).trans
    (Table.Stitch.path (originalChartLiteralSelectedProbePairMatch21 C hc qR V Z hE))

theorem originalChartLiteralSelectedProbeEndZigzag21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z) :
    Zigzag (C.geometry.dg.atLabel V) ((ordinary C.F).model.dg.atLabel Z.val) :=
  (originalChartLiteralSelectedProbeMarkedPath21 C hc qR V Z hE).ends true

#print axioms originalChartSelectedProbePairEntryArrow21
#print axioms originalChartLiteralSelectedProbeMarkedPath21
#print axioms originalChartLiteralSelectedProbeEndZigzag21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
