import HigherReconstruction.DiagonalGraphSmall
import HigherReconstruction.DiagonalWalk

/-!
# The original comparison square commutes on every homogeneous word

The small graph has the exact original C.smallArrow, and the large
graph uses the exact C.supportedPair. On the left, comparing the
graph and then reading it is the same word as applying C.colorIn;
on the right it is the same word as applying C.wholeIn. These are
literal Walk equalities rather than conditions on abstract HH.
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 6700

private theorem audit_graph_left_arrow_at (W : Potential k T) {i j : Unit} {n : ℤ}
    (a : ((Table.single (algebra C.ad)).hom i j).X n) :
    (C.graphSquare W).push (.inl i) (.inl j) n a = (C.colorIn W).push i j n a := by
  cases i
  cases j
  exact C.graph_left W n a

private theorem audit_graph_right_arrow_at (W : Potential k T) {i j : Unit} {n : ℤ}
    (a : ((Table.single (ordinaryAlgebra b)).hom i j).X n) :
    (C.graphSquare W).push (.inr i) (.inr j) n a = C.wholeIn.push i j n a := by
  cases i
  cases j
  exact C.graph_right W n a

theorem audit_original_graph_square_left_same_word (W : Potential k T) {i j : Unit}
    (w : Walk (Table.single (algebra C.ad)) i j) :
    ((w.map (Table.Graph.left C.smallArrow)).map (C.graphSquare W)) =
      (w.map (C.colorIn W)).map (Table.Graph.left (C.supportedPair C.supported W)) := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    simp only [map_cons]
    change Walk.cons (L:=glue (C.supportedPair C.supported W)) ((C.graphSquare W).push (.inl i) (.inl j) p a)
        ((w.map (Table.Graph.left C.smallArrow)).map (C.graphSquare W)) =
      Walk.cons (L:=glue (C.supportedPair C.supported W)) ((C.colorIn W).push i j p a)
        ((w.map (C.colorIn W)).map (Table.Graph.left (C.supportedPair C.supported W)))
    rw [audit_graph_left_arrow_at C W a,ih]

theorem audit_original_graph_square_right_same_word (W : Potential k T) {i j : Unit}
    (w : Walk (Table.single (ordinaryAlgebra b)) i j) :
    ((w.map (Table.Graph.right C.smallArrow)).map (C.graphSquare W)) =
      (w.map C.wholeIn).map (Table.Graph.right (C.supportedPair C.supported W)) := by
  induction w with
  | nil => rfl
  | @cons i j p a w ih =>
    simp only [map_cons]
    change Walk.cons (L:=glue (C.supportedPair C.supported W)) ((C.graphSquare W).push (.inr i) (.inr j) p a)
        ((w.map (Table.Graph.right C.smallArrow)).map (C.graphSquare W)) =
      Walk.cons (L:=glue (C.supportedPair C.supported W)) (C.wholeIn.push i j p a)
        ((w.map C.wholeIn).map (Table.Graph.right (C.supportedPair C.supported W)))
    rw [audit_graph_right_arrow_at C W a,ih]

#print axioms audit_original_graph_square_left_same_word
#print axioms audit_original_graph_square_right_same_word
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
