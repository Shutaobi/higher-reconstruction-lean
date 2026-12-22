import HigherReconstruction.DiagonalBRTVRouteCarriesCancelSameRight21
import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21

/-! Read back the actual object match on the original Fold of V after
cancelling the same supported Coker leg. Removing the full cut keeps
the same two closed maps and inverse-class equations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartLiteralEntry_match_of_sameRightCarry21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (h : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z) :
    Nonempty ((Z2.literal (algebraMap k (P k I)) C.F).dg.Match (ULift.up (Z2.fold V.val)) Z.val) := by
  let q := originalChartLiteralHullEntryQE21 C hc
  have hq : Nonempty ((originalChartLiteralPointHull21 C).dg.Match (q.obj V) Z) :=
    Route.carries_of_sameRight_cancel21 (originalChartLiteralHullEntryRoute21 C hc) qR h
  obtain ⟨m⟩ := hq
  exact ⟨⟨m.f,m.g,m.gf,m.fg⟩⟩

#print axioms originalChartLiteralEntry_match_of_sameRightCarry21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
