import HigherReconstruction.DiagonalBRTVGivenPerfRightChartPointCenterAnnihilator21
import HigherReconstruction.DiagonalBRTVHull
import HigherReconstruction.DiagonalBRTVAdmitHull

/-! The same left probe selected by the actual right-point pullback
generates the original left supported chart. The hull read uses the
same route and retains the finite represented-test and retract data. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31

open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Axis.MatrixBar.FirstJet Fibre

universe u v w

private theorem givenPerf_hullGenerator_reflect21 {k : Type u} [Field k]
    {C D : Category.{u,v,w} k} (r : Route C D) {x : C.Obj} {y : D.Obj}
    (h : r.carries x y) (gen : ∀ Y : D.Obj, D.dg.Hull y Y) :
    ∀ X : C.Obj, C.dg.Hull x X := by
  intro X
  obtain ⟨Y, hXY⟩ := r.total.1 X
  exact (r.hull_iff h hXY).mpr (gen Y)

variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']
variable {R R' : Type u} [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [IsLocalRing R] [IsLocalRing R']

local notation "S₀" => actualSYReferenceSingularity31 k (R:=R)
local notation "T₀" => actualSYReferenceSingularity31 k (R:=R')

theorem actualGivenPerf_rightChartPointPreimage_generates21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (U : Singularity.Comparison A e (S₀)) (T : Singularity.Comparison B e' (T₀))
    (p : OnPerfect (S₀).supported (T₀).supported) :
    ∃ (qL : Route A.normalized.chart.geometry (S₀).supported)
      (qR : Route B.normalized.chart.geometry (T₀).supported)
      (X : (S₀).supported.Obj) (V : A.normalized.chart.geometry.Obj),
      let r := p.descend (U.eligible nz) (T.eligible nz')
      let G := qL.trans (r.trans qR.symm)
      let K := Singularity.supportedResidueLabel31 (T₀)
      qL.carries A.normalized.chart.Kpoint (Singularity.supportedResidueLabel31 (S₀)) ∧
      qR.carries B.normalized.chart.Kpoint K ∧ qL.carries V X ∧
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj K) ∧
      G.carries V B.normalized.chart.Kpoint ∧
      G.center '' {z : B.normalized.chart.geometry.dg.Center | z.val B.normalized.chart.Kpoint = 0} =
        {c : A.normalized.chart.geometry.dg.Center | c.val V = 0} ∧
      ∀ Y : A.normalized.chart.geometry.Obj,
        A.normalized.chart.geometry.dg.Hull V Y ∧
        A.normalized.chart.geometry.dg.Hull A.normalized.chart.Kpoint Y := by
  obtain ⟨qL, qR, X, V, hL, hR, hV, hPerf, hG, hAnn⟩ :=
    actualGivenPerf_rightChartPointCenterAnnihilator21 A B e e' nz nz' U T p
  let r := p.descend (U.eligible nz) (T.eligible nz')
  let G := qL.trans (r.trans qR.symm)
  have hRgen (Y : (T₀).supported.Obj) :
      (T₀).supported.dg.Hull (Singularity.supportedResidueLabel31 (T₀)) Y :=
    Table.Hull.generator (T₀).residue Y
  have hKgen (Y : B.normalized.chart.geometry.Obj) :
      B.normalized.chart.geometry.dg.Hull B.normalized.chart.Kpoint Y :=
    givenPerf_hullGenerator_reflect21 qR hR hRgen Y
  have hVgen (Y : A.normalized.chart.geometry.Obj) : A.normalized.chart.geometry.dg.Hull V Y :=
    givenPerf_hullGenerator_reflect21 G hG hKgen Y
  have hLgen (Y : (S₀).supported.Obj) :
      (S₀).supported.dg.Hull (Singularity.supportedResidueLabel31 (S₀)) Y :=
    Table.Hull.generator (S₀).residue Y
  exact ⟨qL, qR, X, V, hL, hR, hV, hPerf, hG, hAnn,
    fun Y => ⟨hVgen Y, givenPerf_hullGenerator_reflect21 qL hL hLgen Y⟩⟩

#print axioms actualGivenPerf_rightChartPointPreimage_generates21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
