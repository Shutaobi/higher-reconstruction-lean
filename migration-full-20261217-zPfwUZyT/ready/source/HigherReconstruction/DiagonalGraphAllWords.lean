import HigherReconstruction.DiagonalGraphMatrixWords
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




/-- All graph restrictions are specified on individual homogeneous
inputs. The only large-graph → small-graph datum is the stability of
the chosen model of cocycles under restriction along a strict full
dg subcategory. There is no equality of any two coderivations or HH
classes in the input to this step. -/
structure WordData (C : Chart T b) where
  ambient : Atlas.{u,v,ρ} C
  loops : ambient.Loops
  strict : loops.StrictLift
  point : PointWords C loops
  matrix : MatrixGraph.{u,v,ρ} C
  words : MatrixGraph.Words matrix
  pair : ∀ W, PairWords C loops W
  restrict : ∀ W, words.loops.Restricts (pair W).loops (C.graphSquare W)

namespace WordData
variable {C} (H : WordData.{u,v,ρ} C)

def graph : GraphData.{u,v,ρ} C where
  ambient := H.ambient
  point := H.point.full H.strict
  matrix := H.matrix
  pair W := (H.pair W).step
  words := H.words.literal H.point H.strict H.pair H.restrict

def keller := H.graph.keller

theorem evaluation : C.Along H.keller.point.character H.keller.small :=
  H.keller.natural

#print axioms graph
#print axioms evaluation
end WordData

theorem proposition25_words
    (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
    (G : Route C.geometry C'.geometry)
    (A : WordData.{u,v,ρ} C) (A' : WordData.{u,v,ρ} C')
    (P : Book.{u,max u v,(max u v)+1,ρ} k)
    (hc : P.atCategory C.geometry = A.ambient)
    (hc' : P.atCategory C'.geometry = A'.ambient) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_graph C' B B' nF nG G A.graph A'.graph P hc hc'

#print axioms proposition25_words
#check proposition25_words
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
