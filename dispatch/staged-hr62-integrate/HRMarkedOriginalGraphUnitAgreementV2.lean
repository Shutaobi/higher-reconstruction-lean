import HigherReconstruction.HRMarkedOriginalNativeDecoders
import HigherReconstruction.HRMarkedWalkUnitTransport

/-!
# One proved compatibility: the original graph unit at both endpoints

This checks the actual graph unit, not a substitute representative.
Both literal restrictions give the corresponding native endpoint
unit. The already constructed auxiliary map agrees on this class
only. No equality of the auxiliary map with full graph restriction
is inferred.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table
open DiagonalBar.Paint DiagonalBar.Paint.Signed Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 2400000
set_option maxRecDepth 6700

theorem audit_original_graph_reduced_unit_class :
    (source C.ad).bar.cls (-1) (MonoObject.symbolAt (frame C.ad)
      (Cycle.restrict (left_total C.smallArrow) (auditUnitCycle (gluing C.smallEquivalence).dg))) =
      strictOne C.ad := by
  have h : Cycle.restrict (left_total C.smallArrow) (auditUnitCycle (gluing C.smallEquivalence).dg) =
      auditUnitCycle (Table.single (algebra C.ad)) :=
    audit_restrict_unit_cycle (left_total C.smallArrow)
  rw [h,audit_single_unit_cycle (algebra C.ad)]
  exact reduced_one C

theorem audit_original_graph_ordinary_unit_class :
    (fullSource b).bar.cls (-1) (MonoObject.symbolAt (fullFrame b)
      (Cycle.restrict (right_total C.smallArrow) (auditUnitCycle (gluing C.smallEquivalence).dg))) =
      Vector.one b := by
  have h : Cycle.restrict (right_total C.smallArrow) (auditUnitCycle (gluing C.smallEquivalence).dg) =
      auditUnitCycle (Table.single (ordinaryAlgebra b)) :=
    audit_restrict_unit_cycle (right_total C.smallArrow)
  rw [h,audit_single_unit_cycle (ordinaryAlgebra b)]
  exact matrix_one b

theorem audit_original_graph_auxiliary_agrees_on_unit :
    C.auxiliary.run (-1)
      ((source C.ad).bar.cls (-1) (MonoObject.symbolAt (frame C.ad)
        (Cycle.restrict (left_total C.smallArrow) (auditUnitCycle (gluing C.smallEquivalence).dg)))) =
    (fullSource b).bar.cls (-1) (MonoObject.symbolAt (fullFrame b)
      (Cycle.restrict (right_total C.smallArrow) (auditUnitCycle (gluing C.smallEquivalence).dg))) := by
  rw [audit_original_graph_reduced_unit_class C,audit_original_graph_ordinary_unit_class C]
  exact C.auxiliary.one

#print axioms audit_original_graph_reduced_unit_class
#print axioms audit_original_graph_ordinary_unit_class
#print axioms audit_original_graph_auxiliary_agrees_on_unit
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
