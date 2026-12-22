import HigherReconstruction.DiagonalWalkMatrix
import HigherReconstruction.DiagonalWalkPairLift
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


/-- The residual frame interface. All genuine category restrictions
are supplied by the single global Keller panel. At one split chart
we still specify agreement of our chosen homogeneous coordinates with
the ordinary one-object model and the two-object path model, and
Keller §4.6(b,c) on the thick generating residue-field factorization. -/
structure Presentation (C : Chart T b) (Pₛ : Panels.{u,max u v,(max u v)+1} k) where
  ordinary : wholeFrame Pₛ b
  reduced : C.smallFrame Pₛ
  pair : ∀ W, C.PairRead W
  dense : C.DenseInvariance Pₛ

namespace Presentation
variable {C Pₛ} (A : C.Presentation Pₛ)

def data : WordData.{u,v,(max u v)+1} C where
  ambient := (Pₛ.large.atCat C.geometry).reading
  loops := (Pₛ.large.atCat C.geometry).loops
  strict := (Pₛ.large.atCat C.geometry).strict
  point := C.pathPoint Pₛ A.ordinary A.dense
  matrix := C.pathMatrix Pₛ A.reduced A.ordinary
  words := C.matrixWords Pₛ A.reduced A.ordinary
  pair W := C.pathPair Pₛ W A.reduced (A.pair W)
  restrict W := (Pₛ.small.atCat (gluing C.smallEquivalence)).restricts
    (Pₛ.large.atCat (C.attached W)) (C.graphSquare W)

def keller := A.data.keller

theorem natural : C.Along A.keller.point.character A.keller.small := A.keller.natural

#print axioms data
#print axioms natural
end Presentation

theorem proposition25_walk
    (nF : PointRecovery.Corner.Normal a y w b)
    (nG : PointRecovery.Corner.Normal a' y' w' b')
    (G : Route C.geometry C'.geometry)
    (A : C.Presentation Pₛ) (A' : C'.Presentation Pₛ) :
    Zigzag (B.ordinaryP C.ad (fun _ => false)).algebra
      (B'.ordinaryP C'.ad (fun _ => false)).algebra :=
  C.proposition25_keller C' B B' nF nG G A.keller A'.keller (Pₛ.large.trace G)

#print axioms proposition25_walk
#check proposition25_walk
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
