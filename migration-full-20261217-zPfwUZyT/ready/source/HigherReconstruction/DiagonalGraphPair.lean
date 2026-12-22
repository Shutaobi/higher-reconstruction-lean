import HigherReconstruction.DiagonalGraphAgreement
import HigherReconstruction.DiagonalGraphFull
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
variable (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)
local notation "tw" => (twistOdd C.ad W.order W.weight)
local notation "F₀" => (supportedPair C (supported C) W)

def twoHead (z : Cocycle tw (-1)) (i : Bool) : (AdaptedPair.two tt).ZMap i i 0 :=
  Family.reducedCycle tt C.ad (if i then -1 else 0)
    ((source C.ad).bar.empty (-1) (z.atObj i))

/-- Keller graph for the two-color quasi-fully faithful inclusion.
The left transfer is already restricted to color zero (the full
one-object subcategory). On both colors the actual cochain is
retained, not merely its class or an arbitrary family of matrices. -/
structure PairStep (C : Chart T b) (𝒜 : Atlas.{u,v,ρ} C) (W : Potential k T) where
  middle : Reading.{u,max u v,(max u v)+1,ρ} (glue (C.supportedPair C.supported W))
  l : Transfer middle.groups C.smallValues
  r : Transfer middle.groups 𝒜.groups
  left : middle.Rep → Cocycle (twistOdd C.ad W.order W.weight) (-1)
  right : middle.Rep → 𝒜.Rep
  literalL : ∀ x i, C.twoHead W (left x) i = lval (C.supportedPair C.supported W) (middle.jet x) i
  literalR : ∀ x i, ((𝒜.jet (right x)).z i) = rval (C.supportedPair C.supported W) (middle.jet x) i
  toL : ∀ x, l.run (-1) (middle.classOf x) =
    (source C.ad).bar.cls (-1) ((left x).atObj false)
  toR : ∀ x, r.run (-1) (middle.classOf x) = 𝒜.classOf (right x)
  graph_bij : r.Bij

#print axioms twoHead
#check PairStep
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
