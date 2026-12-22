import HigherReconstruction.HRMarkedOriginalPrismNormalizedComparison
import HigherReconstruction.HRMarkedOriginalSignedTaylorReadback
import HigherReconstruction.DiagonalGraphMatrix

/-! Read the genuine original all-word prism comparison as the actual
Chart.auxiliary transfer. At suspended index −1 this is the original
two MonoObject.symbolAt values, not an arbitrary substitute decoder. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian DiagonalWeights DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalDGA DiagonalComparison
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Table
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint DiagonalBar.Paint.Signed Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
  {p : ℤ}

theorem audit_original_prism_graph_auxiliary31 (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    C.auxiliary.run p ((source C.ad).bar.cls p (auditOriginalGraphLeftBar C c)) =
      (fullSource b).bar.cls p (auditOriginalGraphRightBar C c) :=
  audit_original_prism_graph_native_comparison C c

theorem audit_original_graph_auxiliary_degree_zero31 (c : Walk.Cycle (glue C.smallArrow) 0) :
    C.auxiliary.run (-1)
      ((source C.ad).bar.cls (-1) (MonoObject.symbolAt (frame C.ad)
        (Cycle.restrict (left_total C.smallArrow) c))) =
      (fullSource b).bar.cls (-1) (MonoObject.symbolAt (fullFrame b)
        (Cycle.restrict (right_total C.smallArrow) c)) := by
  have h := audit_original_prism_graph_auxiliary31 C (p:=-1) c
  change C.auxiliary.run (-1)
      ((source C.ad).bar.cls (-1) (toBar (p:=-1) (frame C.ad) (Cycle.restrict (left_total C.smallArrow) c))) =
    (fullSource b).bar.cls (-1) (toBar (p:=-1) (fullFrame b) (Cycle.restrict (right_total C.smallArrow) c)) at h
  rw [audit_toBar_eq_original_symbolAt31, audit_toBar_eq_original_symbolAt31] at h
  exact h

#print axioms audit_original_prism_graph_auxiliary31
#print axioms audit_original_graph_auxiliary_degree_zero31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
