import HigherReconstruction.DiagonalBRTVActualChartLiteralGraphAxisClass21
import HigherReconstruction.DiagonalBRTVOriginalChartAxisWordClass21
import HigherReconstruction.DiagonalPaintAtlas

/-! Bind the same native supported coordinate class to the exact
marked point restriction in the frozen Uniform chart. This is the
actual rawOf/presentation/pathPoint restriction, not an arbitrary
map with a prescribed ordinary action. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open Table.Walk (Cycle)
universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

def originalChartLiteralHullAxisBeta21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (H : Hoch.Uniform.{u,u} k) (i : I) :
    (H.panels.large.atCat C.geometry).groups.X (-1) :=
  let Q := originalChartLiteralHullEntryRoute21 C hc
  let E := (Q.trans qR).trans qR.symm
  ((H.panels.large.trace E).result.op.run (-1))
    ((H.panels.large.atCat (originalChartLiteralPointHull21 C)).cls
      (literalPrintedHullCoordinateWord21 C.hb i))

theorem originalChartLiteralHullAxisBeta_pointRestriction21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (H : Hoch.Uniform.{u,u} k) (i : I) :
    let R := (C.rawOf H).keller.point
    let β := originalChartLiteralHullAxisBeta21 C hc qR H i
    R.run.run (-1) β = Vector.z b i ∧
      β = R.lift.run (-1) (Vector.z b i) ∧
      (H.panels.large.atCat C.geometry).reading.act β = C.acting i := by
  let R := (C.rawOf H).keller.point
  let P := H.panels.large
  let β := originalChartLiteralHullAxisBeta21 C hc qR H i
  let a := (P.atCat C.geometry).cls (Cycle.fromCenter (C.axis i))
  have ha : β = a := originalChartLiteralHullEntry_sameRightAxisClass21 C hc qR P i
  have hr : R.run.run (-1) a = Vector.z b i :=
    pointWords_originalAxisWord_restrictClass21 C (P.atCat C.geometry)
      (C.rawOf H).presentation.data.point i
  have hβ : R.run.run (-1) β = Vector.z b i :=
    (congrArg (fun z => R.run.run (-1) z) ha).trans hr
  have hlift : β = R.lift.run (-1) (Vector.z b i) :=
    (R.bijective (-1)).injective (hβ.trans (R.run.after_inv R.bijective (Vector.z b i)).symm)
  have hact : (P.atCat C.geometry).reading.act (R.lift.run (-1) (Vector.z b i)) = C.acting i :=
    R.scalar i
  exact ⟨hβ,hlift,(congrArg (P.atCat C.geometry).reading.act hlift).trans hact⟩

#print axioms originalChartLiteralHullAxisBeta21
#print axioms originalChartLiteralHullAxisBeta_pointRestriction21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
