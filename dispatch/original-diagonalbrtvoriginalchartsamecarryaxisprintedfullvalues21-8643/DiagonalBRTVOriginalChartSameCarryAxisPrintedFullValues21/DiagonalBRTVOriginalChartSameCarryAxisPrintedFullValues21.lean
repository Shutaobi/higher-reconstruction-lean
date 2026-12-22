import HigherReconstruction.DiagonalBRTVActualChartSameKellerFullCuts21
import HigherReconstruction.DiagonalBRTVOriginalChartSameCarryAxisHeadBoundary21
import HigherReconstruction.DiagonalPaintAtlas

/-! The printed fullValues class of the right axis is read from the
actual original ambient representative on the fixed route. The same
representative gives the literal selected singleton class and the
signed minus-one head filler at that very selected left object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open Table.Walk

universe u
variable {k I J : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalChartSameCarry_axisPrintedFullValuesAndHead21
    (C : Chart T b) (C' : Chart U b')
    (G : Route C.geometry C'.geometry) (V : C.geometry.Obj)
    (hCarry : G.carries V C'.Kpoint) (hHull : C.geometry.dg.Hull V C.Kpoint)
    (H : Hoch.Uniform.{u,u} k) (i : J) :
    let P₀ := H.panels.large
    let t := Cycle.fromCenter (C'.axis i)
    let β := (P₀.atCat C'.geometry).cls t
    let x := (P₀.trace G).result.op.run (-1) β
    let D := (C.rawOf H).ordinary
    let d := D.via (C.atGenerator H.panels)
    let E := Hoch.selectedLiteralFullAt21 C.geometry.dg V
    let hE := Hoch.selectedLiteralFullAt_total21 C.geometry.dg V
    let s := H.panels.across (C:=Hoch.solo (C.geometry.dg.atLabel V)) (D:=C.geometry) E hE
    let hs := (C.actualSameChartKellerCuts_bij21 H V hHull).2
    ∃ c : Cycle C.geometry.dg 0,
      (P₀.atCat C.geometry).cls c = x ∧
      (fullSource b).bar.cls (-1) (D.image C.wholeIn C.whole_total c) = d.run (-1) x ∧
      d.run (-1) ((s.run.inv hs).run (-1)
        ((H.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))).cls
          (Cycle.restrict hE c))) = d.run (-1) x ∧
      ∃ h : (C.geometry.dg.hom V V).X (-1),
        (C.geometry.dg.hom V V).d (-1) h = (c.jet.z V).val := by
  intro P₀ t β x D d E hE s hs
  let M := P₀.atCat C.geometry
  let N := H.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))
  have ha :
      (∃ c : Cycle C.geometry.dg 0, M.cls c = x) ∧
        ∀ c : Cycle C.geometry.dg 0, M.cls c = x →
          ∃ h : (C.geometry.dg.hom V V).X (-1),
            (C.geometry.dg.hom V V).d (-1) h = (c.jet.z V).val :=
    C.originalChartSameCarry_axisHeadBoundary21 C' G V hCarry H i
  obtain ⟨⟨c,hc⟩,hhead⟩ := ha
  have hD : d.run (-1) (M.cls c) =
      (fullSource b).bar.cls (-1) (D.image C.wholeIn C.whole_total c) :=
    D.via_class (C.atGenerator H.panels) c
  have hv : s.run.run (-1) (M.cls c) = N.cls (Cycle.restrict hE c) :=
    s.induces c
  have hi : (s.run.inv hs).run (-1) (N.cls (Cycle.restrict hE c)) = x :=
    (congrArg ((s.run.inv hs).run (-1)) hv.symm).trans
      ((s.run.inv_after hs (M.cls c)).trans hc)
  exact ⟨c,hc,hD.symm.trans (congrArg (d.run (-1)) hc),
    congrArg (d.run (-1)) hi,hhead c hc⟩

#print axioms originalChartSameCarry_axisPrintedFullValuesAndHead21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
