import HigherReconstruction.HRMarkedGraphSquareSameWords
import HigherReconstruction.DiagonalWalkTransfer
import HigherReconstruction.DiagonalWalkPoint

/-!
# Same-cochain restriction through the actual comparison square

Pulling a genuine cochain through the small/large comparison and
then a small graph leg yields the same coefficient as first pulling
through the large leg and then to the actual colour / ordinary
point. The proof uses the checked equality of original paths and
injective homogeneous arrow coordinates, not an HH transfer axiom.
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
open Table.Walk Table.Graph
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 2700000
set_option maxRecDepth 6900

def auditGraphColourTotal (W : Potential k T) : Total (C.colorIn W) :=
  fun _ _ => C.color_full W


theorem audit_original_graph_square_left_same_pull (W : Potential k T) {i j : Unit} {p n : ℤ}
    (f : TermsAt (glue (C.supportedPair C.supported W)) p)
    (w : Walk (Table.single (algebra C.ad)) i j) (h : w.deg+p=n) :
    pull (left_total C.smallArrow) (pull (C.graph_full W) f) w h =
      pull (auditGraphColourTotal C W) (pull (left_total (C.supportedPair C.supported W)) f) w h := by
  cases i
  cases j
  let u := w.map (Table.Graph.left C.smallArrow)
  let v := w.map (C.colorIn W)
  have hu : u.deg+p=n := by
    change (w.map (Table.Graph.left C.smallArrow)).deg+p=n
    rw [deg_map,h]
  have hv : v.deg+p=n := by
    change (w.map (C.colorIn W)).deg+p=n
    rw [deg_map,h]
  have hu' : (u.map (C.graphSquare W)).deg+p=n := by rw [deg_map,hu]
  have hv' : (v.map (Table.Graph.left (C.supportedPair C.supported W))).deg+p=n := by rw [deg_map,hv]
  have H0 : pull (left_total C.smallArrow) (pull (C.graph_full W) f) w h =
      pull (C.graph_full W) f u hu :=
    (pull_fits (left_total C.smallArrow) (pull (C.graph_full W) f)) w h
  have H1 : (C.colorIn W).push () () n (pull (C.graph_full W) f u hu) = f (u.map (C.graphSquare W)) hu' := by
    rw [← C.graph_left W]
    exact (pull_fits (C.graph_full W) f) u hu
  have H2 :
      (C.colorIn W).push () () n
        (pull (auditGraphColourTotal C W) (pull (left_total (C.supportedPair C.supported W)) f) w h) =
        pull (left_total (C.supportedPair C.supported W)) f v hv :=
      (pull_fits (auditGraphColourTotal C W) (pull (left_total (C.supportedPair C.supported W)) f)) w h
  have H3 : pull (left_total (C.supportedPair C.supported W)) f v hv =
      f (v.map (Table.Graph.left (C.supportedPair C.supported W))) hv' :=
    (pull_fits (left_total (C.supportedPair C.supported W)) f) v hv
  apply (C.color_full W n).injective
  exact ((congrArg ((C.colorIn W).push () () n) H0).trans H1).trans
    ((term_congr f (audit_original_graph_square_left_same_word C W w)).trans (H2.trans H3).symm)

#print axioms audit_original_graph_square_left_same_pull

theorem audit_original_graph_square_right_same_pull (W : Potential k T) {i j : Unit} {p n : ℤ}
    (f : TermsAt (glue (C.supportedPair C.supported W)) p)
    (w : Walk (Table.single (ordinaryAlgebra b)) i j) (h : w.deg+p=n) :
    pull (right_total C.smallArrow) (pull (C.graph_full W) f) w h =
      pull C.whole_total (pull (right_total (C.supportedPair C.supported W)) f) w h := by
  cases i
  cases j
  let u := w.map (Table.Graph.right C.smallArrow)
  let v := w.map C.wholeIn
  have hu : u.deg+p=n := by
    change (w.map (Table.Graph.right C.smallArrow)).deg+p=n
    rw [deg_map,h]
  have hv : v.deg+p=n := by
    change (w.map C.wholeIn).deg+p=n
    rw [deg_map,h]
  have hu' : (u.map (C.graphSquare W)).deg+p=n := by rw [deg_map,hu]
  have hv' : (v.map (Table.Graph.right (C.supportedPair C.supported W))).deg+p=n := by rw [deg_map,hv]
  have H0 : pull (right_total C.smallArrow) (pull (C.graph_full W) f) w h =
      pull (C.graph_full W) f u hu :=
    (pull_fits (right_total C.smallArrow) (pull (C.graph_full W) f)) w h
  have H1 : C.wholeIn.push () () n (pull (C.graph_full W) f u hu) = f (u.map (C.graphSquare W)) hu' := by
    rw [← C.graph_right W]
    exact (pull_fits (C.graph_full W) f) u hu
  have H2 :
      C.wholeIn.push () () n
        (pull C.whole_total (pull (right_total (C.supportedPair C.supported W)) f) w h) =
        pull (right_total (C.supportedPair C.supported W)) f v hv :=
      (pull_fits C.whole_total (pull (right_total (C.supportedPair C.supported W)) f)) w h
  have H3 : pull (right_total (C.supportedPair C.supported W)) f v hv =
      f (v.map (Table.Graph.right (C.supportedPair C.supported W))) hv' :=
    (pull_fits (right_total (C.supportedPair C.supported W)) f) v hv
  apply (C.whole_full n).injective
  exact ((congrArg (C.wholeIn.push () () n) H0).trans H1).trans
    ((term_congr f (audit_original_graph_square_right_same_word C W w)).trans (H2.trans H3).symm)

#print axioms audit_original_graph_square_right_same_pull

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
