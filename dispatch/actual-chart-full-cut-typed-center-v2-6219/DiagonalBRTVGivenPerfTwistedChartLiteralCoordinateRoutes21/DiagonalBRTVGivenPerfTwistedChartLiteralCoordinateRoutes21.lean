import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntryCenter21
import HigherReconstruction.DiagonalBRTVGivenPerfTwistedChartLiteralRoutes21

/-! The actual given Perf image and both printed marks use one right
supported Coker leg. Choose the right chart leg as the strict original
full entry followed by that same Coker leg; an older existential chart
route is not equated to this chosen route. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']
local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualCanonicalGivenPerf_twistedChartLiteralCoordinateRoutes21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (W : Potential k A.normalized.T)
    (N : Hoch.Model (literalTargetCoordinateTable21 B.normalized.chart.F)) :
    let H := actualRightChartPrintedHull21 B.normalized.chart.hb
    let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
    let XW := Singularity.originalChartTwistLabel21 (A:=A) W
    let Q : Route B.normalized.chart.geometry H :=
      Chart.originalChartLiteralHullEntryRoute21 B.normalized.chart (Source.splitClosed B)
    ∃ (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
      (Gₗ : Route A.normalized.chart.geometry H) (qR : Route H (T₀).supported)
      (X : (S₀).supported.Obj) (Y : (T₀).supported.Obj)
      (V : B.normalized.chart.geometry.Obj) (Z : H.Obj),
      let E := (Q.trans qR).trans qR.symm
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y) ∧
      qR.carries Z Y ∧ qR.carries K₁ (Singularity.supportedResidueLabel31 (T₀)) ∧
      G.carries XW V ∧ Gₗ.carries XW Z ∧ E.carries V Z ∧
      E.carries B.normalized.chart.Kpoint K₁ ∧
      (∀ z : H.dg.Center, G.center (E.center z) = Gₗ.center z) ∧
      ∀ i : J, E.center (literalPrintedCoordinateHullCenter21 N B.normalized.chart.hb i) =
        B.normalized.chart.acting (P₀:=B.normalized.chart.thick) i := by
  obtain ⟨qL,qR,X,Y,Z,_,hW,hPerf,hK,hZ⟩ :=
    actualCanonicalGivenPerf_twistedLiteralHullImage21 A B e e' nz nz' L M p W
  let H := actualRightChartPrintedHull21 B.normalized.chart.hb
  let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
  let Q : Route B.normalized.chart.geometry H :=
    Chart.originalChartLiteralHullEntryRoute21 B.normalized.chart (Source.splitClosed B)
  obtain ⟨V,hV⟩ := Q.total.2 Z
  have hpt : Q.carries B.normalized.chart.Kpoint K₁ :=
    Chart.originalChartLiteralHullEntry_carriesPoint21 B.normalized.chart (Source.splitClosed B)
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz L
  let T := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' M
  let r := p.descend (U.eligible nz) (T.eligible nz')
  have hr : r.carries X Y := p.carries (U.eligible nz) (T.eligible nz') hPerf
  let qC := Q.trans qR
  let G := qL.trans (r.trans qC.symm)
  let Gₗ := qL.trans (r.trans qR.symm)
  let E := qC.trans qR.symm
  have hCV : qC.carries V Y := ⟨Z,hV,hZ⟩
  have hCP : qC.carries B.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (T₀)) :=
    ⟨K₁,hpt,hK⟩
  have hG : G.carries (Singularity.originalChartTwistLabel21 (A:=A) W) V := ⟨X,hW,Y,hr,hCV⟩
  have hGl : Gₗ.carries (Singularity.originalChartTwistLabel21 (A:=A) W) Z := ⟨X,hW,Y,hr,hZ⟩
  have hEZ : E.carries V Z := ⟨Y,hCV,hZ⟩
  have hEK : E.carries B.normalized.chart.Kpoint K₁ :=
    ⟨Singularity.supportedResidueLabel31 (T₀),hCP,hK⟩
  exact ⟨G,Gₗ,qR,X,Y,V,Z,hPerf,hZ,hK,hG,hGl,hEZ,hEK,
    fun z => qL.center_read_via_same_ambient21 r qC qR z,
    fun i => Chart.originalChartLiteralHullEntry_sameRightCoordinateCenter21
      B.normalized.chart (Source.splitClosed B) qR N i⟩

#print axioms actualCanonicalGivenPerf_twistedChartLiteralCoordinateRoutes21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
