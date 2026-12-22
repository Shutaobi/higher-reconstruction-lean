import HigherReconstruction.HRMarkedAuditHZeroRestriction
import HigherReconstruction.HRMarkedNativeOneObjectGraded
import HigherReconstruction.DiagonalGraphSmall

/-!
# The same original small graph has both actual degree-zero reads

Restrict the same marked cycle to the literal left/right inclusions
of C.smallArrow. The resulting Taylor values are the exact original
word outputs on the corresponding objects. Both quotient formulas
use the actual boundary restriction on that same model. These are
the degree-zero data, not Keller's density/bijectivity theorem.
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
set_option maxHeartbeats 2600000
set_option maxRecDepth 6900

local notation "B" => (gluing C.smallEquivalence).dg

def auditSmallGraphLeftNativeRep (c : Walk.Cycle B 0) : (source C.ad).bar.cycles (-1) :=
  MonoObject.symbolAt (frame C.ad) (Cycle.restrict (left_total C.smallArrow) c)

def auditSmallGraphRightNativeRep (c : Walk.Cycle B 0) : (fullSource b).bar.cycles (-1) :=
  MonoObject.symbolAt (fullFrame b) (Cycle.restrict (right_total C.smallArrow) c)

theorem audit_small_graph_left_native_literal (c : Walk.Cycle B 0) :
    (frame C.ad).Taylor (auditSmallGraphLeftNativeRep C c) = c.output (.inl ()) := by
  rw [auditSmallGraphLeftNativeRep,MonoObject.symbolAt_eq]
  exact Terms.Along.ident (Cycle.restrict_output (left_total C.smallArrow) c ())

theorem audit_small_graph_right_native_literal (c : Walk.Cycle B 0) :
    (fullFrame b).Taylor (auditSmallGraphRightNativeRep C c) = c.output (.inr ()) := by
  rw [auditSmallGraphRightNativeRep,MonoObject.symbolAt_eq]
  exact Terms.Along.ident (Cycle.restrict_output (right_total C.smallArrow) c ())

def auditSmallGraphLeftNativeHZero (Q : Hoch.Model.{u,max u v,0,t} B)
    (a : Q.groups.X (-1)) : (source C.ad).bar.HH (-1) :=
  (auditNativeOneObjectModel (frame C.ad)).auditHZeroRestrict Q (left_total C.smallArrow) a

def auditSmallGraphRightNativeHZero (Q : Hoch.Model.{u,max u v,0,t} B)
    (a : Q.groups.X (-1)) : (fullSource b).bar.HH (-1) :=
  (auditNativeOneObjectModel (fullFrame b)).auditHZeroRestrict Q (right_total C.smallArrow) a

theorem audit_small_graph_left_native_induces (Q : Hoch.Model.{u,max u v,0,t} B)
    (c : Walk.Cycle B 0) :
    auditSmallGraphLeftNativeHZero C Q (Q.cls c) =
      (source C.ad).bar.cls (-1) (auditSmallGraphLeftNativeRep C c) := by
  unfold auditSmallGraphLeftNativeHZero
  rw [Hoch.Model.audit_hzero_restrict_mk]
  rfl

theorem audit_small_graph_right_native_induces (Q : Hoch.Model.{u,max u v,0,t} B)
    (c : Walk.Cycle B 0) :
    auditSmallGraphRightNativeHZero C Q (Q.cls c) =
      (fullSource b).bar.cls (-1) (auditSmallGraphRightNativeRep C c) := by
  unfold auditSmallGraphRightNativeHZero
  rw [Hoch.Model.audit_hzero_restrict_mk]
  rfl

#print axioms audit_small_graph_left_native_literal
#print axioms audit_small_graph_right_native_literal
#print axioms audit_small_graph_left_native_induces
#print axioms audit_small_graph_right_native_induces
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
