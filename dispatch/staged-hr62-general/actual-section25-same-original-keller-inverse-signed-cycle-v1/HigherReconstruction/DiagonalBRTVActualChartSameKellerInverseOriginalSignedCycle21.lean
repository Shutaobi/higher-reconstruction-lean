import HigherReconstruction.DiagonalBRTVActualChartSameKellerFullCuts21

/-! Invert the two restrictions on the actual common original chart.
The inverse row at the selected literal End is identified by one
ambient signed cocycle, whose two literal restrictions lie in the
prescribed classes. This says neither that the two probes are the
same label nor that their representatives agree as raw cochains. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open Table.Walk

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem actualSameChartKellerInverseRow_iff_originalSignedCycle21
    (C : Chart T b) (P : Hoch.Uniform.{u,v} k)
    (V : C.geometry.Obj) (hV : C.geometry.dg.Hull V C.Kpoint)
    (cV : Cycle (Table.single (C.geometry.dg.atLabel V)) 0)
    (cK : Cycle (Table.single (ordinaryAlgebra b)) 0) :
    let E := Hoch.selectedLiteralFullAt21 C.geometry.dg V
    let hE := Hoch.selectedLiteralFullAt_total21 C.geometry.dg V
    let s := P.panels.across (C:=Hoch.solo (C.geometry.dg.atLabel V)) (D:=C.geometry) E hE
    let t := C.atGenerator P.panels
    let hs := (C.actualSameChartKellerCuts_bij21 P V hV).2
    t.run.run (-1) ((s.run.inv hs).run (-1)
      ((P.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))).cls cV)) =
      (P.panels.small.atCat (Hoch.solo (ordinaryAlgebra b))).cls cK ↔
    ∃ c : Cycle C.geometry.dg 0,
      Cohomologous (Cycle.restrict C.whole_total c) cK ∧
      Cohomologous (Cycle.restrict hE c) cV := by
  intro E hE s t hs
  let M := P.panels.large.atCat C.geometry
  let K := P.panels.small.atCat (Hoch.solo (ordinaryAlgebra b))
  let V₀ := P.panels.small.atCat (Hoch.solo (C.geometry.dg.atLabel V))
  let x := (s.run.inv hs).run (-1) (V₀.cls cV)
  let f := t.run.run (-1)
  let g := s.run.run (-1)
  change f x = K.cls cK ↔ _
  have hv : g x = V₀.cls cV := s.run.after_inv hs (V₀.cls cV)
  constructor
  · intro h
    obtain ⟨c,hc⟩ := M.onto x
    refine ⟨c,(K.exactness _ _).mp ?_,(V₀.exactness _ _).mp ?_⟩
    · exact (t.induces c).symm.trans ((congrArg f hc).trans h)
    · exact (s.induces c).symm.trans ((congrArg g hc).trans hv)
  · rintro ⟨c,hK,hSelected⟩
    have hsame : g (M.cls c) = V₀.cls cV :=
      (s.induces c).trans ((V₀.exactness _ _).mpr hSelected)
    have hx : x = M.cls c := (hs (-1)).1 (hv.trans hsame.symm)
    exact (congrArg f hx).trans ((t.induces c).trans ((K.exactness _ _).mpr hK))

#print axioms actualSameChartKellerInverseRow_iff_originalSignedCycle21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
