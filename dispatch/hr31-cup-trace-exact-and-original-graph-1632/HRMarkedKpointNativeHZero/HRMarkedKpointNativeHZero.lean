import HigherReconstruction.HRMarkedAuditHZeroRestriction
import HigherReconstruction.HRMarkedNativeOneObjectGraded
import HigherReconstruction.DiagonalWalkPoint

/-!
# Literal original Kpoint representative and H⁰ restriction

This supplies the original point representative, its same-word
Taylor read, and its induced degree-zero class map, without taking a
whole FullMap or arbitrary point representative as input. It does
not assert a graded linear transfer or the Keller dense bijection.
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
universe u v t
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800

def auditKpointNativeRep (c : Walk.Cycle C.geometry.dg 0) :
    (fullSource b).bar.cycles (-1) :=
  MonoObject.symbolAt (fullFrame b) (Cycle.restrict C.whole_total c)

theorem audit_kpoint_native_rep_literal (c : Walk.Cycle C.geometry.dg 0) :
    Terms.Along (C.wholeIn.arrow.f () ()) ((fullFrame b).Taylor (auditKpointNativeRep C c))
      (c.output C.Kpoint) := by
  rw [auditKpointNativeRep,MonoObject.symbolAt_eq]
  exact Cycle.restrict_output C.whole_total c ()

def auditKpointNativeHZeroMap (Q : Hoch.Model.{u,max u v,(max u v)+1,t} C.geometry.dg)
    (a : Q.groups.X (-1)) : (fullSource b).bar.HH (-1) :=
  (auditNativeOneObjectModel (fullFrame b)).auditHZeroRestrict Q C.whole_total a

theorem audit_kpoint_native_hzero_map_induces
    (Q : Hoch.Model.{u,max u v,(max u v)+1,t} C.geometry.dg) (c : Walk.Cycle C.geometry.dg 0) :
    auditKpointNativeHZeroMap C Q (Q.cls c) = (fullSource b).bar.cls (-1) (auditKpointNativeRep C c) := by
  unfold auditKpointNativeHZeroMap
  rw [Hoch.Model.audit_hzero_restrict_mk]
  rfl

#print axioms audit_kpoint_native_rep_literal
#print axioms audit_kpoint_native_hzero_map_induces
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
