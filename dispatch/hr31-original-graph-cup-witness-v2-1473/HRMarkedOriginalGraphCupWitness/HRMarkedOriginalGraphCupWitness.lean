import HigherReconstruction.HRMarkedWalkCupTransport

/-!
# Restriction of a witnessed cup on the actual marked graph

A witness here is a closed multilinear Walk cycle whose terms really
are the native cut formula at every input. The proof restricts those
same cycles and the same multiplication on the two real graph legs
and on the original dense-generator inclusion. It neither constructs
a general multi-object witness nor assumes an operation on P₀.
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T} {F : L.Embedding M} {r s : ℤ}

def AuditCupWitness (c : Walk.Cycle L r) (d : Walk.Cycle L s)
    (e : Walk.Cycle L (r+s)) : Prop :=
  ∀ {x y : S} {n : ℤ} (w : Walk L x y) (h : w.deg+(r+s)=n),
    e.terms w h =
      auditWalkCup (k:=k) (L:=L) (r:=r) (s:=s) c.terms d.terms w h

theorem audit_restrict_cup_witness (Q : Total F)
    {c : Walk.Cycle M r} {d : Walk.Cycle M s} {e : Walk.Cycle M (r+s)}
    (h : AuditCupWitness c d e) :
    AuditCupWitness (Cycle.restrict Q c) (Cycle.restrict Q d) (Cycle.restrict Q e) := by
  intro x y n w e₀
  apply (Q x y n).injective
  have W := (Fits.audit_map_walk_cup (k:=k) (r:=r) (s:=s)
    (Cycle.restrict_eq Q c) (Cycle.restrict_eq Q d)) w e₀
  exact ((Cycle.restrict_eq Q e) w e₀).trans
    ((h (w.map F) (by rw [deg_map,e₀])).trans W.symm)

#print axioms audit_restrict_cup_witness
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
open Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} {r s : ℤ} (C : Chart T b)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6200

theorem audit_same_graph_cup_witness
    {c : Walk.Cycle (gluing C.smallEquivalence).dg r}
    {d : Walk.Cycle (gluing C.smallEquivalence).dg s}
    {e : Walk.Cycle (gluing C.smallEquivalence).dg (r+s)}
    (h : AuditCupWitness c d e) :
    AuditCupWitness (Cycle.restrict (left_total C.smallArrow) c)
      (Cycle.restrict (left_total C.smallArrow) d)
      (Cycle.restrict (left_total C.smallArrow) e) ∧
    AuditCupWitness (Cycle.restrict (right_total C.smallArrow) c)
      (Cycle.restrict (right_total C.smallArrow) d)
      (Cycle.restrict (right_total C.smallArrow) e) :=
  ⟨audit_restrict_cup_witness (left_total C.smallArrow) h,
    audit_restrict_cup_witness (right_total C.smallArrow) h⟩

theorem audit_generator_cup_witness
    {c : Walk.Cycle C.geometry.dg r} {d : Walk.Cycle C.geometry.dg s}
    {e : Walk.Cycle C.geometry.dg (r+s)} (h : AuditCupWitness c d e) :
    AuditCupWitness (Cycle.restrict C.whole_total c)
      (Cycle.restrict C.whole_total d) (Cycle.restrict C.whole_total e) :=
  audit_restrict_cup_witness C.whole_total h

#print axioms audit_same_graph_cup_witness
#print axioms audit_generator_cup_witness
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
