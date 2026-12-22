import HigherReconstruction.DiagonalBRTVActualChartSameKellerFullCuts21
import HigherReconstruction.DiagonalBRTVGivenPerfRightChartPointPreimageGenerates21

/-! Apply named Keller density on the original left point and the
same V selected by the unmarked Perf comparison. The target is the
very same original left chart for both restrictions. -/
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

theorem actualGivenPerf_rightPreimage_sameLeftKellerCuts21
    (A : Split k I D) (B : Split k J D')
    (e : R ≃ₐ[k] Hyp A.potential) (e' : R' ≃ₐ[k] Hyp B.potential)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (U : Singularity.Comparison A e (S₀)) (T : Singularity.Comparison B e' (T₀))
    (p : OnPerfect (S₀).supported (T₀).supported) (P : Hoch.Uniform.{u,u} k) :
    ∃ (qL : Route A.normalized.chart.geometry (S₀).supported)
      (qR : Route B.normalized.chart.geometry (T₀).supported)
      (X : (S₀).supported.Obj) (V : A.normalized.chart.geometry.Obj),
      let r := p.descend (U.eligible nz) (T.eligible nz')
      let G := qL.trans (r.trans qR.symm)
      let K := Singularity.supportedResidueLabel31 (T₀)
      p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj K) ∧
      qL.carries V X ∧ G.carries V B.normalized.chart.Kpoint ∧
      G.center '' {z : B.normalized.chart.geometry.dg.Center | z.val B.normalized.chart.Kpoint = 0} =
        {c : A.normalized.chart.geometry.dg.Center | c.val V = 0} ∧
      (A.normalized.chart.atGenerator P.panels).run.Bij ∧
      (P.panels.across (C := Hoch.solo (A.normalized.chart.geometry.dg.atLabel V))
        (D := A.normalized.chart.geometry) (Hoch.selectedLiteralFullAt21 A.normalized.chart.geometry.dg V)
        (Hoch.selectedLiteralFullAt_total21 A.normalized.chart.geometry.dg V)).run.Bij := by
  obtain ⟨qL, qR, X, V, _, _, hV, hp, hG, hAnn, hgen⟩ :=
    actualGivenPerf_rightChartPointPreimage_generates21 A B e e' nz nz' U T p
  obtain ⟨hK, hSel⟩ := A.normalized.chart.actualSameChartKellerCuts_bij21 P V
    (hgen A.normalized.chart.Kpoint).1
  exact ⟨qL, qR, X, V, hp, hV, hG, hAnn, hK, hSel⟩

#print axioms actualGivenPerf_rightPreimage_sameLeftKellerCuts21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
