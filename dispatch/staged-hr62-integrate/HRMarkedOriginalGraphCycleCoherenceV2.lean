import HigherReconstruction.HRMarkedGraphSquareSamePull
import HigherReconstruction.HRMarkedOriginalNativeDecoders

/-!
# Actual same-cycle and native H⁰ coherence through the graph square

The two paths already agree on every original homogeneous word.
Proof irrelevance for the closedness and linearity fields then gives
the same restricted cycle, and the genuine native quotient reads
are equal. These are the actual original graph paths, not auxiliary.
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
open DiagonalBar.Paint DiagonalBar.Paint.Signed Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

private theorem originalGraphCycleTermsEq
    {U : DiagonalDGA.Algebra.{u,max u v} k} {r : ℤ}
    {c d : Walk.Cycle (Table.single U) r} (h : @c.terms = @d.terms) :
    c=d := by
  cases c
  cases d
  congr

theorem audit_original_graph_square_left_same_cycle (W : Potential k T) {r : ℤ}
    (c : Walk.Cycle (glue (C.supportedPair C.supported W)) r) :
    Cycle.restrict (left_total C.smallArrow) (Cycle.restrict (C.graph_full W) c) =
      Cycle.restrict (auditGraphColourTotal C W)
        (Cycle.restrict (left_total (C.supportedPair C.supported W)) c) := by
  apply originalGraphCycleTermsEq
  funext x y n w h
  exact audit_original_graph_square_left_same_pull C W c.terms w h

theorem audit_original_graph_square_right_same_cycle (W : Potential k T) {r : ℤ}
    (c : Walk.Cycle (glue (C.supportedPair C.supported W)) r) :
    Cycle.restrict (right_total C.smallArrow) (Cycle.restrict (C.graph_full W) c) =
      Cycle.restrict C.whole_total
        (Cycle.restrict (right_total (C.supportedPair C.supported W)) c) := by
  apply originalGraphCycleTermsEq
  funext x y n w h
  exact audit_original_graph_square_right_same_pull C W c.terms w h

theorem audit_original_graph_square_left_same_native_hzero (W : Potential k T)
    (c : Walk.Cycle (glue (C.supportedPair C.supported W)) 0) :
    (auditNativeOneObjectModel (frame C.ad)).cls
        (Cycle.restrict (left_total C.smallArrow) (Cycle.restrict (C.graph_full W) c)) =
      (auditNativeOneObjectModel (frame C.ad)).cls
        (Cycle.restrict (auditGraphColourTotal C W)
          (Cycle.restrict (left_total (C.supportedPair C.supported W)) c)) :=
  congrArg (auditNativeOneObjectModel (frame C.ad)).cls
    (audit_original_graph_square_left_same_cycle C W c)

theorem audit_original_graph_square_right_same_native_hzero (W : Potential k T)
    (c : Walk.Cycle (glue (C.supportedPair C.supported W)) 0) :
    (auditNativeOneObjectModel (fullFrame b)).cls
        (Cycle.restrict (right_total C.smallArrow) (Cycle.restrict (C.graph_full W) c)) =
      (auditNativeOneObjectModel (fullFrame b)).cls
        (Cycle.restrict C.whole_total
          (Cycle.restrict (right_total (C.supportedPair C.supported W)) c)) :=
  congrArg (auditNativeOneObjectModel (fullFrame b)).cls
    (audit_original_graph_square_right_same_cycle C W c)

#print axioms audit_original_graph_square_left_same_cycle
#print axioms audit_original_graph_square_right_same_cycle
#print axioms audit_original_graph_square_left_same_native_hzero
#print axioms audit_original_graph_square_right_same_native_hzero
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
