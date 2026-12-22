import HigherReconstruction.DiagonalWalkPoint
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




open Table.Graph Table.Walk
variable (Pₛ : Panels.{u,max u v,(max u v)+1} k)
set_option maxHeartbeats 2500000
set_option maxRecDepth 6200


abbrev leftSmall := Pₛ.small.restrict
  (C:=solo (algebra C.ad)) (D:=gluing C.smallEquivalence)
  (Table.Graph.left C.smallArrow) (left_total _)

abbrev rightSmall := Pₛ.small.restrict
  (C:=solo (ordinaryAlgebra b)) (D:=gluing C.smallEquivalence)
  (Table.Graph.right C.smallArrow) (right_total _)

variable (D₀ : C.smallFrame Pₛ) (D : wholeFrame Pₛ b)

def pathMatrix : MatrixGraph.{u,v,(max u v)+1} C where
  middle := (Pₛ.small.atCat (gluing C.smallEquivalence)).reading
  l := D₀.via (C.leftSmall Pₛ)
  r := D.via (C.rightSmall Pₛ)
  left x := D₀.image _ (left_total C.smallArrow) x.down
  right x := D.image _ (right_total C.smallArrow) x.down
  toL x := D₀.via_class (C.leftSmall Pₛ) x.down
  toR x := D.via_class (C.rightSmall Pₛ) x.down
  bijL _ := D₀.via_bij (C.leftSmall Pₛ) (Pₛ.small.qL C.smallEquivalence)
  bijR := D.via_bij (C.rightSmall Pₛ) (Pₛ.small.qR C.smallEquivalence)

def matrixWords : MatrixGraph.Words (C.pathMatrix Pₛ D₀ D) where
  loops := (Pₛ.small.atCat (gluing C.smallEquivalence)).loops
  l x := Terms.Along.ident (D₀.along _ (left_total C.smallArrow) x.down)
  r x := Terms.Along.ident (D.along _ (right_total C.smallArrow) x.down)

#print axioms pathMatrix
#print axioms matrixWords
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
