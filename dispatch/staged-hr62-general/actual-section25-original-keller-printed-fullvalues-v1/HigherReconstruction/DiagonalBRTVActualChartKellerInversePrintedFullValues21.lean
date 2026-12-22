import HigherReconstruction.DiagonalBRTVActualChartSameKellerInverseOriginalSignedCycle21
import HigherReconstruction.DiagonalPaintAtlas

/-! Read the same inverse restriction row in the actual printed
fullValues model by the frozen chart's homogeneous decoder. The
printed class is tested by the literal decoder of a restriction
of one original ambient signed cycle, not by an abstract bijection. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open Table.Walk

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem actualSameChartKellerInverseRow_printedFullValues_iff21
    (C : Chart T b) (H : Hoch.Uniform.{u,v} k)
    (V : C.geometry.Obj) (hV : C.geometry.dg.Hull V C.Kpoint)
    (cV : Cycle (Table.single (C.geometry.dg.atLabel V)) 0)
    (z : (fullValues b).X (-1)) :
    let E := Hoch.selectedLiteralFullAt21 C.geometry.dg V
    let hE := Hoch.selectedLiteralFullAt_total21 C.geometry.dg V
    let s := H.panels.across (C:=Hoch.solo (C.geometry.dg.atLabel V)) (D:=C.geometry) E hE
    let t := C.atGenerator H.panels
    let hs := (C.actualSameChartKellerCuts_bij21 H V hV).2
    let D := (C.rawOf H).ordinary
    D.run.run (-1) (t.run.run (-1) ((s.run.inv hs).run (-1)
      ((H.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))).cls cV))) = z ↔
    ∃ c : Cycle C.geometry.dg 0,
      Cohomologous (Cycle.restrict hE c) cV ∧
      (fullSource b).bar.cls (-1) (D.image C.wholeIn C.whole_total c) = z := by
  intro E hE s t hs D
  let K := H.panels.small.atCat (Hoch.solo (ordinaryAlgebra b))
  let V₀ := H.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))
  let x := t.run.run (-1) ((s.run.inv hs).run (-1) (V₀.cls cV))
  let f := D.run.run (-1)
  change f x = z ↔ _
  obtain ⟨y,hy⟩ := (D.bij (-1)).2 z
  obtain ⟨cK,hK⟩ := K.onto y
  have hp : f (K.cls cK) = z := (congrArg f hK).trans hy
  have hrow :
      x = K.cls cK ↔ ∃ c : Cycle C.geometry.dg 0,
        Cohomologous (Cycle.restrict C.whole_total c) cK ∧
        Cohomologous (Cycle.restrict hE c) cV :=
    C.actualSameChartKellerInverseRow_iff_originalSignedCycle21 H V hV cV cK
  have hd (c : Cycle C.geometry.dg 0) :
      f (K.cls (Cycle.restrict C.whole_total c)) =
        (fullSource b).bar.cls (-1) (D.image C.wholeIn C.whole_total c) :=
    D.quotient (Cycle.restrict C.whole_total c)
  constructor
  · intro h
    have hx : x = K.cls cK := (D.bij (-1)).1 (h.trans hp.symm)
    obtain ⟨c,hc,hv⟩ := hrow.mp hx
    have he : K.cls (Cycle.restrict C.whole_total c) = K.cls cK :=
      (K.exactness _ _).mpr hc
    exact ⟨c,hv,(hd c).symm.trans ((congrArg f he).trans hp)⟩
  · rintro ⟨c,hc,he⟩
    have hk : K.cls (Cycle.restrict C.whole_total c) = K.cls cK :=
      (D.bij (-1)).1 ((hd c).trans (he.trans hp.symm))
    have hx : x = K.cls cK :=
      hrow.mpr ⟨c,(K.exactness _ _).mp hk,hc⟩
    exact (congrArg f hx).trans hp

#print axioms actualSameChartKellerInverseRow_printedFullValues_iff21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
