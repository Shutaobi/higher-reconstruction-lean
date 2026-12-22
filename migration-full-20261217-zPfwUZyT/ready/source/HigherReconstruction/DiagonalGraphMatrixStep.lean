import HigherReconstruction.DiagonalGraphSmall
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
/-- Keller's two graph restrictions for the one-object
quasi-equivalence B₀ → B. The all-arity representatives on the two
ends are the existing matrix Hochschild cocycles, not arbitrary
models isomorphic to their cohomology. -/
structure MatrixGraph (C : Chart T b) where
  middle : Reading.{u,max u v,0,ρ} (glue C.smallArrow)
  l : Transfer middle.groups C.smallValues
  r : Transfer middle.groups (fullValues b)
  left : middle.Rep → (source C.ad).bar.cycles (-1)
  right : middle.Rep → (fullSource b).bar.cycles (-1)
  toL : ∀ x, l.run (-1) (middle.classOf x) = (source C.ad).bar.cls (-1) (left x)
  toR : ∀ x, r.run (-1) (middle.classOf x) = (fullSource b).bar.cls (-1) (right x)
  bijL : Quasi (incl C.ad).f → l.Bij
  bijR : r.Bij

namespace MatrixGraph
variable {C} (P : MatrixGraph.{u,v,ρ} C)

def reduced : ReducedRestriction C where
  pull := (P.r.inv P.bijR).thenMap P.l
  bij h := Transfer.bij_comp (P.r.inv_bij _) (P.bijL h)

theorem same_class (y : P.middle.Rep) :
    P.reduced.pull.run (-1) ((fullSource b).bar.cls (-1) (P.right y)) =
      (source C.ad).bar.cls (-1) (P.left y) := by
  rw [← P.toR,← P.toL]
  change P.l.run (-1) ((P.r.inv P.bijR).run (-1) (P.r.run (-1) _)) = _
  rw [P.r.inv_after]

#print axioms reduced
#print axioms same_class
end MatrixGraph
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
