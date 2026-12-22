import HigherReconstruction.DiagonalBRTVOriginalChartSameCarryAxisHeadBoundary21
import HigherReconstruction.DiagonalBRTVActualLiteralHullAxisBetaPointRestriction21

/-! Pass through the actual right literal hull on the fixed right
chart leg. The same printed literal point carries to the designated
right mark, and the lifted literal axis is the strict chart axis
before it is pulled through the unchanged full comparison G. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open Table.Walk (Cycle)

universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalChartSameCarry_literalRightAxisHeadBoundary21
    (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S S' : Category.{u,u,u+1} k}
    (qL : Route C.geometry S) (r : Route S S') (qR : Route C'.geometry S')
    (V : C.geometry.Obj) (Y : S'.Obj)
    (hG : (qL.trans (r.trans qR.symm)).carries V C'.Kpoint)
    (hR : qR.carries C'.Kpoint Y) (H : Hoch.Uniform.{u,u} k) (i : J) :
    let E := originalChartLiteralHullEntryRoute21 C' hc
    let q := E.symm.trans qR
    let G := qL.trans (r.trans qR.symm)
    let β := originalChartLiteralHullAxisBeta21 C' hc q H i
    let x := (H.panels.large.trace G).result.op.run (-1) β
    q.carries ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ Y ∧
    β = (H.panels.large.atCat C'.geometry).cls (Cycle.fromCenter (C'.axis i)) ∧
    (∃ c : Cycle C.geometry.dg 0, (H.panels.large.atCat C.geometry).cls c = x) ∧
      ∀ c : Cycle C.geometry.dg 0, (H.panels.large.atCat C.geometry).cls c = x →
        ∃ h : (C.geometry.dg.hom V V).X (-1),
          (C.geometry.dg.hom V V).d (-1) h = (c.jet.z V).val := by
  intro E q G β x
  have hE : E.carries C'.Kpoint
      ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ :=
    originalChartLiteralHullEntry_carriesPoint21 C' hc
  have hq : q.carries ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ Y :=
    ⟨C'.Kpoint,hE,hR⟩
  have hb : β = (H.panels.large.atCat C'.geometry).cls (Cycle.fromCenter (C'.axis i)) :=
    originalChartLiteralHullEntry_sameRightAxisClass21 C' hc q H.panels.large i
  have hx : x = (H.panels.large.trace G).result.op.run (-1)
      ((H.panels.large.atCat C'.geometry).cls (Cycle.fromCenter (C'.axis i))) :=
    congrArg (fun z : (H.panels.large.atCat C'.geometry).groups.X (-1) =>
      (H.panels.large.trace G).result.op.run (-1) z) hb
  refine ⟨hq,hb,?_⟩
  rw [hx]
  exact originalChartSameCarry_axisHeadBoundary21 C C' G V hG H i

#print axioms originalChartSameCarry_literalRightAxisHeadBoundary21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
