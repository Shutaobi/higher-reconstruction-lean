import HigherReconstruction.DiagonalGraphDecoded
import HigherReconstruction.DiagonalGraphLoops
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open DiagonalBar (Frame)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {T : Finset I} {F : P k I} {p q : ℤ}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000
open FormalCoordinateErasure FormalSeriesPartial
namespace FirstJet
variable {m n : ℕ} {s : ℤ} {u v : End k I}
local notation "Ef" => Point.E (omitted0 k T)
local notation "em" => omitted0 k T
open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts insert_symbol homotopy_exact)
variable [CharZero k] {x y : L k T} {r t : ℤ} {f : Co k (Index k T)}
namespace Chart
variable (C : Chart T b)
variable {J₀ : Type v} [Fintype J₀] [DecidableEq J₀] {U : Finset J₀}
variable {b' : J₀ → P k J₀} (C' : Chart U b')
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
open PointRecovery.Morita.Hoch
universe ρ
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')




open Table.Graph
/-- The representative on the large glued graph restricted to the
two-color algebra and to the framed chart. The homogeneous formula
for both colors is uniform. -/
structure PairWords (C : Chart T b) {A : Atlas.{u,v,ρ} C} (V : A.Loops)
    (W : Potential k T) where
  middle : Reading.{u,max u v,(max u v)+1,ρ} (glue (C.supportedPair C.supported W))
  loops : middle.Loops
  l : Transfer middle.groups C.smallValues
  r : Transfer middle.groups A.groups
  left : middle.Rep → Cocycle (twistOdd C.ad W.order W.weight) (-1)
  right : middle.Rep → A.Rep
  literalL : ∀ x i, Terms.Along (C.colorAt W i) ((frame C.ad).Taylor ((left x).atObj i))
    (loops.run x (.inl i))
  literalR : ∀ x, V.Pull loops (Table.Graph.right (C.supportedPair C.supported W)) (right x) x
  toL : ∀ x, l.run (-1) (middle.classOf x) =
    (source C.ad).bar.cls (-1) ((left x).atObj false)
  toR : ∀ x, r.run (-1) (middle.classOf x) = A.classOf (right x)
  graph_bij : r.Bij

namespace PairWords
variable {C} {A : Atlas.{u,v,ρ} C} {V : A.Loops} {W : Potential k T} (Q : PairWords C V W)

theorem left_empty (x : Q.middle.Rep) (i : Bool) :
    C.twoHead W (Q.left x) i = lval (C.supportedPair C.supported W) (Q.middle.jet x) i := by
  apply Subtype.ext
  change (C.twoHead W (Q.left x) i).val = ((Q.middle.jet x).z (.inl i)).val
  rw [← C.pair_empty,← Q.loops.empty]
  exact Q.literalL x i [] PUnit.unit

def step : PairStep C A W where
  middle := Q.middle
  l := Q.l
  r := Q.r
  left := Q.left
  right := Q.right
  literalL := Q.left_empty
  literalR x i := Subtype.ext (V.head Q.loops _ (Q.literalR x) i)
  toL := Q.toL
  toR := Q.toR
  graph_bij := Q.graph_bij

#print axioms left_empty
#print axioms step
end PairWords
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
