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
open PointRecovery.Morita.Hoch (left_total right_total)
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar.Paint DiagonalBar.Paint.Signed Table.Walk Table.Graph
universe u v s₁ s₂
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
  {p : ℤ}

theorem audit_original_prism_graph_auxiliary31 (c : Walk.Cycle (glue C.smallArrow) (p+1)) :
    C.auxiliary.run p ((source C.ad).bar.cls p (auditOriginalGraphLeftBar C c)) =
      (fullSource b).bar.cls p (auditOriginalGraphRightBar C c) :=
  audit_original_prism_graph_native_comparison C c

omit [CharZero k] in
private theorem audit_restrict_original_cycle_cast31
    {S₁ : Type s₁} {S₂ : Type s₂}
    {L : Table.{u,max u v,s₁} k S₁} {M : Table.{u,max u v,s₂} k S₂}
    {A : L.Embedding M} (q : Total A) {r s : ℤ} (e : r=s) (c : Walk.Cycle M r) :
    Cycle.restrict q (cast (congrArg (Walk.Cycle M) e) c) =
      cast (congrArg (Walk.Cycle L) e) (Cycle.restrict q c) := by
  subst s
  rfl

theorem audit_original_graph_auxiliary_degree_zero31 (c : Walk.Cycle (glue C.smallArrow) 0) :
    C.auxiliary.run (-1)
      ((source C.ad).bar.cls (-1) (MonoObject.symbolAt (frame C.ad)
        (Cycle.restrict (left_total C.smallArrow) c))) =
      (fullSource b).bar.cls (-1) (MonoObject.symbolAt (fullFrame b)
        (Cycle.restrict (right_total C.smallArrow) c)) := by
  let e : (0 : ℤ) = ((-1 : ℤ)+1) := by decide
  let cc : Walk.Cycle (glue C.smallArrow) ((-1 : ℤ)+1) :=
    cast (congrArg (Walk.Cycle (glue C.smallArrow)) e) c
  have h := audit_original_prism_graph_auxiliary31 C (p:=-1) cc
  have hl : Cycle.restrict (left_total C.smallArrow) cc =
      auditZeroWalkForBar31 (Cycle.restrict (left_total C.smallArrow) c) :=
    audit_restrict_original_cycle_cast31 (left_total C.smallArrow) e c
  have hr : Cycle.restrict (right_total C.smallArrow) cc =
      auditZeroWalkForBar31 (Cycle.restrict (right_total C.smallArrow) c) :=
    audit_restrict_original_cycle_cast31 (right_total C.smallArrow) e c
  change C.auxiliary.run (-1)
      ((source C.ad).bar.cls (-1) (toBar (p:=-1) (frame C.ad) (Cycle.restrict (left_total C.smallArrow) cc))) =
    (fullSource b).bar.cls (-1) (toBar (p:=-1) (fullFrame b) (Cycle.restrict (right_total C.smallArrow) cc)) at h
  rw [hl,hr] at h
  let L := Cycle.restrict (left_total C.smallArrow) c
  let M := Cycle.restrict (right_total C.smallArrow) c
  have hL : toBar (p:=-1) (frame C.ad) (auditZeroWalkForBar31 L) =
      MonoObject.symbolAt (frame C.ad) L :=
    audit_toBar_eq_original_symbolAt31 (frame C.ad) L
  have hM : toBar (p:=-1) (fullFrame b) (auditZeroWalkForBar31 M) =
      MonoObject.symbolAt (fullFrame b) M :=
    audit_toBar_eq_original_symbolAt31 (fullFrame b) M
  have l := congrArg (fun t : (source C.ad).bar.cycles (-1) =>
    C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) t)) hL
  have m := congrArg (fun t : (fullSource b).bar.cycles (-1) => (fullSource b).bar.cls (-1) t) hM
  exact l.symm.trans (h.trans m)

#print axioms audit_original_prism_graph_auxiliary31
#print axioms audit_original_graph_auxiliary_degree_zero31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
