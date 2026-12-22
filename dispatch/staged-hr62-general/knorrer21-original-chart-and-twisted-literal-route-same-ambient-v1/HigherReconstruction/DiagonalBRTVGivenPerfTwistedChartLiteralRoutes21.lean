import HigherReconstruction.DiagonalBRTVCanonicalRightChartLiteralConnector21
import HigherReconstruction.DiagonalBRTVGivenPerfTwistedLiteralHullImage21

/-! Use the single set of witnesses of the admitted right Hull image
construction. The original chart route and the literal Hull route
have the same left comparison and the same given Perf descent; the
right connector preserves both the printed mark and this twist image. -/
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

theorem actualCanonicalGivenPerf_twistedChartLiteralRoutes21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (L : ConstructedProjectiveQuartetInputs31 (F:=A.normalized.potential)
      (Source.presentation A e))
    (M : ConstructedProjectiveQuartetInputs31 (F:=B.normalized.potential)
      (Source.presentation B e'))
    (p : OnPerfect (S₀).supported (T₀).supported) (W : Potential k A.normalized.T) :
    let H := actualRightChartPrintedHull21 B.normalized.chart.hb
    let K₁ := actualRightChartPrintedHullPoint21 B.normalized.chart.hb
    let XW := Singularity.originalChartTwistLabel21 (A:=A) W
    ∃ (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
      (Gₗ : Route A.normalized.chart.geometry H)
      (E : Route B.normalized.chart.geometry H)
      (V : B.normalized.chart.geometry.Obj) (Z : H.Obj),
      G.carries XW V ∧ Gₗ.carries XW Z ∧ E.carries V Z ∧
      E.carries B.normalized.chart.Kpoint K₁ ∧ (∀ z : H.dg.Center, G.center (E.center z) = Gₗ.center z) := by
  obtain ⟨qL,qR,X,Y,Z,_,hW,hPerf,hK,hZ⟩ :=
    actualCanonicalGivenPerf_twistedLiteralHullImage21 A B e e' nz nz' L M p W
  obtain ⟨qC,V,hCV,hCK,hCZ⟩ := actualRightChartLiteralConnector21 B e' nz' M qR Y Z hK hZ
  let U := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 A e nz L
  let T := actualSYCanonicalComparisonOfConstructedProjectiveQuartet31 B e' nz' M
  let r := p.descend (U.eligible nz) (T.eligible nz')
  have hr : r.carries X Y := p.carries (U.eligible nz) (T.eligible nz') hPerf
  let G := qL.trans (r.trans qC.symm)
  let Gₗ := qL.trans (r.trans qR.symm)
  let E := qC.trans qR.symm
  have hG : G.carries (Singularity.originalChartTwistLabel21 (A:=A) W) V := ⟨X,hW,Y,hr,hCV⟩
  have hGl : Gₗ.carries (Singularity.originalChartTwistLabel21 (A:=A) W) Z := ⟨X,hW,Y,hr,hZ⟩
  exact ⟨G,Gₗ,E,V,Z,hG,hGl,hCZ,hCK,fun z => qL.center_read_via_same_ambient21 r qC qR z⟩

#print axioms actualCanonicalGivenPerf_twistedChartLiteralRoutes21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
