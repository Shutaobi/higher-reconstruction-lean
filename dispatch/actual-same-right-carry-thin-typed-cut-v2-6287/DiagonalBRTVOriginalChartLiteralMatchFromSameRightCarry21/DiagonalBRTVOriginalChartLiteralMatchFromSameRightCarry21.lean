import HigherReconstruction.DiagonalBRTVRouteCarriesCancelSameRight21
import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21
import HigherReconstruction.DiagonalBRTVForwardFullCutForgetMatch21

/-! Read back the actual object match on the original Fold of V after
cancelling the same supported Coker leg. Removing the full cut keeps
the same two closed maps and inverse-class equations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartLiteralEntry_match_of_sameRightCarry21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (h : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z) :
    Nonempty ((Z2.literal (algebraMap k (P k I)) C.F).dg.Match (ULift.up (Z2.fold V.val)) Z.val) := by
  let B := (ordinary C.F).model
  let P := B.dg.Hull (nativeAllKoszulPrintedPointLabel31 C.hb)
  let q : QuasiEquivalence C.geometry (Slice.cut B P) := originalChartLiteralHullEntryQE21 C hc
  let Y : Subtype P := Z
  have hq : (Route.forward q).carries V Y :=
    Route.carries_of_sameRight_cancel21 (originalChartLiteralHullEntryRoute21 C hc) qR h
  have hm : Nonempty (B.dg.Match (q.obj V).val Y.val) :=
    QuasiEquivalence.forwardCarryForgetFullTargetCut21 q hq
  have hFold : (q.obj V).val = (ULift.up (Z2.fold V.val) : B.Obj) := rfl
  exact Eq.mp (congrArg (fun X : B.Obj => Nonempty (B.dg.Match X Y.val)) hFold) hm

#print axioms originalChartLiteralEntry_match_of_sameRightCarry21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
