import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntry21
import HigherReconstruction.DiagonalEnhancementRestrict

/-! Keep the same supplied right route and the same two right labels.
The whole selected probe moves to its supplied literal image; the other
colour is the independent original point on each side. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChartLiteralPathOfSelectedProbeAndPoint21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    {K : S.Obj}
    (hK : qR.carries ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩ K)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z) :
    let H := originalChartLiteralPointHull21 C
    let K₁ : H.Obj := ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩
    (C.geometry.dg.full (fun i : Bool => if i then V else C.Kpoint)).Path
      (H.dg.full (fun i : Bool => if i then Z else K₁)) := by
  let H := originalChartLiteralPointHull21 C
  let K₁ : H.Obj := ⟨nativeAllKoszulPrintedPointLabel31 C.hb,Table.Hull.base⟩
  let Q : Route C.geometry H := originalChartLiteralHullEntryRoute21 C hc
  let E : Route C.geometry H := (Q.trans qR).trans qR.symm
  have hp : Q.carries C.Kpoint K₁ := originalChartLiteralHullEntry_carriesPoint21 C hc
  have hEP : E.carries C.Kpoint K₁ := ⟨K,⟨K₁,hp,hK⟩,hK⟩
  exact E.restrict (fun i : Bool => if i then V else C.Kpoint)
    (fun i : Bool => if i then Z else K₁) (by
      intro i
      cases i
      · exact hEP
      · exact hE)

#print axioms originalChartLiteralPathOfSelectedProbeAndPoint21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
