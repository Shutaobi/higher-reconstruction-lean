import HigherReconstruction.DiagonalBRTVActualRightCanonicalLiteralSupportFixedMark21
import HigherReconstruction.DiagonalBRTVGivenPerfTwistedChartLiteralCoordinateRoutes21

/-! The same actual given Perf comparison determines the two chart
routes and the right marked cut before choosing W. Only the object
witnesses in those fixed routes vary with the subsequent twist. -/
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

theorem actualCanonicalGivenPerf_fixedChartLiteralCoordinateRoutes21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported)
    (N : Hoch.Model (literalTargetCoordinateTable21 B.normalized.chart.F)) :
    let H := actualRightChartPrintedHull21 B.normalized.chart.hb
    let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
    let Q : Route B.normalized.chart.geometry H :=
      Chart.originalChartLiteralHullEntryRoute21 B.normalized.chart (Source.splitClosed B)
    ∃ (qL : Route A.normalized.chart.geometry (S₀).supported)
      (qR : Route H (T₀).supported)
      (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
      (Gₗ : Route A.normalized.chart.geometry H),
      let E := (Q.trans qR).trans qR.symm
      qL.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (S₀)) ∧
      qR.carries K₁ (Singularity.supportedResidueLabel31 (T₀)) ∧
      E.carries B.normalized.chart.Kpoint K₁ ∧
      (∀ z : H.dg.Center, G.center (E.center z) = Gₗ.center z) ∧
      (∀ i : J, E.center (literalPrintedCoordinateHullCenter21 N B.normalized.chart.hb i) =
        B.normalized.chart.acting (P₀:=B.normalized.chart.thick) i) ∧
      ∀ (W : Potential k A.normalized.T),
        let XW := Singularity.originalChartTwistLabel21 (A:=A) W
        ∃ (X : (S₀).supported.Obj) (Y : (T₀).supported.Obj)
          (V : B.normalized.chart.geometry.Obj) (Z : H.Obj),
          qL.carries XW X ∧
          p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y) ∧
          qR.carries Z Y ∧ G.carries XW V ∧ Gₗ.carries XW Z ∧ E.carries V Z := by
  let H := actualRightChartPrintedHull21 B.normalized.chart.hb
  let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
  let Q : Route B.normalized.chart.geometry H :=
    Chart.originalChartLiteralHullEntryRoute21 B.normalized.chart (Source.splitClosed B)
  obtain ⟨qL,hKL⟩ := actualSYCanonicalConstructedProjectiveSupported_mark31 A e nz L
  obtain ⟨qR,hKR⟩ := actualRightCanonicalLiteralSupport_fixedMark21 B e' nz' M
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz L
  let T := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' M
  let hd := T.eligible nz'
  let r := p.descend (U.eligible nz) hd
  let qC := Q.trans qR
  let G := qL.trans (r.trans qC.symm)
  let Gₗ := qL.trans (r.trans qR.symm)
  let E := qC.trans qR.symm
  have hpt : Q.carries B.normalized.chart.Kpoint K₁ :=
    Chart.originalChartLiteralHullEntry_carriesPoint21 B.normalized.chart (Source.splitClosed B)
  have hEK : E.carries B.normalized.chart.Kpoint K₁ :=
    ⟨Singularity.supportedResidueLabel31 (T₀),⟨K₁,hpt,hKR⟩,hKR⟩
  refine ⟨qL,qR,G,Gₗ,hKL,hKR,hEK,?_,?_,?_⟩
  · intro z
    exact qL.center_read_via_same_ambient21 r qC qR z
  · intro i
    exact Chart.originalChartLiteralHullEntry_sameRightCoordinateCenter21
      B.normalized.chart (Source.splitClosed B) qR N i
  · intro W
    let XW := Singularity.originalChartTwistLabel21 (A:=A) W
    obtain ⟨X,hW⟩ := qL.total.1 XW
    obtain ⟨PZ,hPZ⟩ := p.equiv.total.1 (p.left.yoneda.obj X)
    obtain ⟨Y,⟨m⟩⟩ := (p.right.collapse hd.1 hd.2).dense PZ
    have hPerf : p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y) :=
      p.equiv.replete (Table.Match.refl _ _) m.rev hPZ
    have hr : r.carries X Y := p.carries (U.eligible nz) hd hPerf
    obtain ⟨Z,hZ⟩ := qR.total.2 Y
    obtain ⟨V,hV⟩ := Q.total.2 Z
    have hCV : qC.carries V Y := ⟨Z,hV,hZ⟩
    exact ⟨X,Y,V,Z,hW,hPerf,hZ,⟨X,hW,Y,hr,hCV⟩,⟨X,hW,Y,hr,hZ⟩,⟨Y,hCV,hZ⟩⟩

#print axioms actualCanonicalGivenPerf_fixedChartLiteralCoordinateRoutes21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
