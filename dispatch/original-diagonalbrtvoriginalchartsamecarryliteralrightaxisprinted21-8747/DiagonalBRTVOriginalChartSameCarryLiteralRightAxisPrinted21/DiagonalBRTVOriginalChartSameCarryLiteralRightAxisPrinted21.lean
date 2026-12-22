import HigherReconstruction.DiagonalBRTVOriginalChartSameCarryLiteralRightAxis21
import HigherReconstruction.DiagonalBRTVOriginalChartSameCarryAxisPrintedFullValues21

/-! On the fixed original two-chart route, read the actual literal
right axis as the printed right coordinate and its pullback as the
printed left fullValues class. The same cocycle gives the selected
left singleton inverse read and the signed head boundary there. -/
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

theorem originalChartSameCarry_literalRightAxisPrintedFullValues21
    (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S S' : Category.{u,u,u+1} k}
    (qL : Route C.geometry S) (r : Route S S') (qR : Route C'.geometry S')
    (V : C.geometry.Obj) (Y : S'.Obj)
    (hG : (qL.trans (r.trans qR.symm)).carries V C'.Kpoint)
    (hR : qR.carries C'.Kpoint Y) (hHull : C.geometry.dg.Hull V C.Kpoint)
    (H : Hoch.Uniform.{u,u} k) (i : J) :
    let Q := originalChartLiteralHullEntryRoute21 C' hc
    let q := Q.symm.trans qR
    let G := qL.trans (r.trans qR.symm)
    let β := originalChartLiteralHullAxisBeta21 C' hc q H i
    let x := (H.panels.large.trace G).result.op.run (-1) β
    let D := (C.rawOf H).ordinary
    let d := D.via (C.atGenerator H.panels)
    let E := Hoch.selectedLiteralFullAt21 C.geometry.dg V
    let hE := Hoch.selectedLiteralFullAt_total21 C.geometry.dg V
    let s := H.panels.across (C:=Hoch.solo (C.geometry.dg.atLabel V)) (D:=C.geometry) E hE
    let hs := (C.actualSameChartKellerCuts_bij21 H V hHull).2
    q.carries ⟨nativeAllKoszulPrintedPointLabel31 C'.hb,Table.Hull.base⟩ Y ∧
    (C'.rawOf H).keller.point.run.run (-1) β = Vector.z b' i ∧
    ∃ c : Cycle C.geometry.dg 0,
      (H.panels.large.atCat C.geometry).cls c = x ∧
      (fullSource b).bar.cls (-1) (D.image C.wholeIn C.whole_total c) = d.run (-1) x ∧
      d.run (-1) ((s.run.inv hs).run (-1)
        ((H.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))).cls
          (Cycle.restrict hE c))) = d.run (-1) x ∧
      ∃ h : (C.geometry.dg.hom V V).X (-1),
        (C.geometry.dg.hom V V).d (-1) h = (c.jet.z V).val := by
  intro Q q G β x D d E hE s hs
  obtain ⟨hq,hβ,_⟩ :=
    originalChartSameCarry_literalRightAxisHeadBoundary21 C C' hc qL r qR V Y hG hR H i
  have hr : (C'.rawOf H).keller.point.run.run (-1) β = Vector.z b' i :=
    (originalChartLiteralHullAxisBeta_pointRestriction21 C' hc q H i).1
  have hx : x = (H.panels.large.trace G).result.op.run (-1)
      ((H.panels.large.atCat C'.geometry).cls (Cycle.fromCenter (C'.axis i))) :=
    congrArg (fun z : (H.panels.large.atCat C'.geometry).groups.X (-1) =>
      (H.panels.large.trace G).result.op.run (-1) z) hβ
  refine ⟨hq,hr,?_⟩
  rw [hx]
  exact originalChartSameCarry_axisPrintedFullValuesAndHead21 C C' G V hG hHull H i

#print axioms originalChartSameCarry_literalRightAxisPrintedFullValues21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
