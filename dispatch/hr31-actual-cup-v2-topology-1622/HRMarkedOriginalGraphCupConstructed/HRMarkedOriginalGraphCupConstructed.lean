import HigherReconstruction.HRMarkedGeneralCupCycle
import HigherReconstruction.HRMarkedOriginalGraphHZeroCup

/-!
# The actual original graph has its required cup witness

The general construction is a closed multilinear witness on the
same original graph itself, rather than a premise or a one-object
stand-in. The already checked original restrictions and native
H⁰ quotient maps can now read it without assuming that witness.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {F : L.Embedding M} {r s : ℤ}

theorem audit_general_cycle_cup_has_witness (c : Walk.Cycle L r) (d : Walk.Cycle L s) :
    AuditCupWitness c d (auditGeneralWalkCupCycle (k:=k) (L:=L) c d) := by
  intro x y n w h
  exact audit_general_walk_cup_cycle_terms (k:=k) (L:=L) c d w h

theorem audit_general_cycle_cup_restrict_terms (Q : Total F)
    (c : Walk.Cycle M r) (d : Walk.Cycle M s) :
    AuditCupWitness (Cycle.restrict Q c) (Cycle.restrict Q d)
      (Cycle.restrict Q (auditGeneralWalkCupCycle (k:=k) (L:=M) c d)) :=
  audit_restrict_cup_witness Q (audit_general_cycle_cup_has_witness (k:=k) (L:=M) c d)

#print axioms audit_general_cycle_cup_has_witness
#print axioms audit_general_cycle_cup_restrict_terms
end HigherReconstruction.PointRecovery.Morita.Table.Walk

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
open DiagonalBar.Paint.Signed DiagonalBar.NativeCup Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600

theorem audit_same_graph_constructed_hzero_cup
    (c d : Walk.Cycle (gluing C.smallEquivalence).dg 0) :
    (auditReducedGraphClass C (auditGeneralWalkCupCycle c d) =
      auditNativeHZeroCup (source C.ad) (auditReducedGraphClass C c) (auditReducedGraphClass C d)) ∧
    (auditOrdinaryGraphClass C (auditGeneralWalkCupCycle c d) =
      auditNativeHZeroCup (fullSource b) (auditOrdinaryGraphClass C c) (auditOrdinaryGraphClass C d)) :=
  audit_same_graph_hzero_cup C (audit_general_cycle_cup_has_witness c d)

theorem audit_generator_constructed_hzero_cup (c d : Walk.Cycle C.geometry.dg 0) :
    auditGeneratorGraphClass C (auditGeneralWalkCupCycle c d) =
      auditNativeHZeroCup (fullSource b) (auditGeneratorGraphClass C c) (auditGeneratorGraphClass C d) :=
  audit_generator_hzero_cup C (audit_general_cycle_cup_has_witness c d)

#print axioms audit_same_graph_constructed_hzero_cup
#print axioms audit_generator_constructed_hzero_cup
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
