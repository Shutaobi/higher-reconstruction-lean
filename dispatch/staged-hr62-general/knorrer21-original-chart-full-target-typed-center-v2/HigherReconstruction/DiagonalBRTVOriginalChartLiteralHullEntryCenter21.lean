import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21
import HigherReconstruction.DiagonalBRTVLiteralPrintedCoordinateHullCenter21
import HigherReconstruction.DiagonalBRTVForwardFullCutCenterRead21

/-! Read the original derived coordinate class on the same full cut,
at every label. Both Hom maps are the one raw chart entry map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
universe u v w
variable {k : Type u} [Field k] {C D S : Category.{u,v,w} k}

theorem center_cancel_same_right21 (e : Route C D) (q : Route D S) (z : D.dg.Center) :
    ((e.trans q).trans q.symm).center z = e.center z := by
  change e.center (q.center (q.center.symm z)) = e.center z
  rw [Equiv.apply_symm_apply]

#print axioms center_cancel_same_right21
end HigherReconstruction.PointRecovery.Morita.Route

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartLiteralHullEntry_coordinateCenter21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    (M : Hoch.Model (literalTargetCoordinateTable21 C.F)) (i : I) :
    (originalChartLiteralHullEntryRoute21 C hc).center
      (literalPrintedCoordinateHullCenter21 M C.hb i) = C.acting (P₀:=C.thick) i := by
  let q := originalChartLiteralHullEntryQE21 C hc
  let e := Z2.framedLiteralEntry21 (algebraMap k (P k I)) C.F C.thick
  let z := (Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) C.F (MvPowerSeries.X i)).jet.center
  let c : (originalChartLiteralPointHull21 C).dg.Center := literalPrintedCoordinateHullCenter21 M C.hb i
  have hraw : e.restrictCenter z = C.acting (P₀:=C.thick) i :=
    originalChartLiteralRawEntry_coordinate_center21 C i
  have hval (Y : (originalChartLiteralPointHull21 C).Obj) : c.val Y = z.val Y.val :=
    literalTargetCoordinateCenter_read21 M i Y.val
  have he : QuasiEquivalence.forgetTargetCut21 q = e := rfl
  calc
    _ = (QuasiEquivalence.forgetTargetCut21 q).restrictCenter z :=
      QuasiEquivalence.fullTargetCut_center21 q c z hval
    _ = e.restrictCenter z :=
      congrArg (fun j : C.geometry.dg.Embedding (ordinary C.F).model.dg => j.restrictCenter z) he
    _ = _ := hraw

theorem originalChartLiteralHullEntry_sameRightCoordinateCenter21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (q : Route (originalChartLiteralPointHull21 C) S)
    (M : Hoch.Model (literalTargetCoordinateTable21 C.F)) (i : I) :
    (((originalChartLiteralHullEntryRoute21 C hc).trans q).trans q.symm).center
      (literalPrintedCoordinateHullCenter21 M C.hb i) = C.acting (P₀:=C.thick) i :=
  (Route.center_cancel_same_right21 (originalChartLiteralHullEntryRoute21 C hc) q _).trans
    (originalChartLiteralHullEntry_coordinateCenter21 C hc M i)

#print axioms originalChartLiteralHullEntry_coordinateCenter21
#print axioms originalChartLiteralHullEntry_sameRightCoordinateCenter21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
