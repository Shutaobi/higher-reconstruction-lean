import HigherReconstruction.DiagonalGraphComposites
import HigherReconstruction.DiagonalGraphBook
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




/-- Point and graph restrictions for a single chart, with literal
restriction on the strict full embedding of the smaller graph.
No HH equality of the two composites is supplied. -/
structure GraphData (C : Chart T b) where
  ambient : Atlas.{u,v,ρ} C
  point : FullRestriction C ambient
  matrix : MatrixGraph.{u,v,ρ} C
  pair : ∀ W, PairStep C ambient W
  words : matrix.Literal point pair

def GraphData.keller {C : Chart T b} (A : GraphData.{u,v,ρ} C) : KellerData.{u,v,ρ} C where
  ambient := A.ambient
  point := A.point
  small := A.matrix.reduced
  pair := A.pair
  compose := A.matrix.compose A.point A.pair A.words

theorem proposition25_graph
    (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
    (G : Route C.geometry C'.geometry)
    (A : GraphData.{u,v,ρ} C) (A' : GraphData.{u,v,ρ} C')
    (P : Book.{u,max u v,(max u v)+1,ρ} k)
    (hc : P.atCategory C.geometry = A.ambient)
    (hc' : P.atCategory C'.geometry = A'.ambient) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_keller C' B B' nF nG G A.keller A'.keller (P.compile G hc hc')

#print axioms GraphData.keller
#print axioms proposition25_graph
#check proposition25_graph
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
