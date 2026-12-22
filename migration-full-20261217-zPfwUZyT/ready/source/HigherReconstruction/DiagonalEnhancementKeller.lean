import HigherReconstruction.DiagonalEnhancementSupports
import HigherReconstruction.DiagonalEnhancementAdapted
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
open GeneratorAction Keller
open Keller.Restriction
universe c d
variable {D₀ : Type c} [CategoryTheory.Category.{d} D₀] [CategoryTheory.Preadditive D₀]
  {D : Triangles D₀} {X Y : D₀} {A : Ambient k D}
  {b' : J₀ → P k J₀} (C' : Chart U b') (M : Restriction A b X) (N : Restriction A b' Y)
  (hM : Keller46 M) (hN : Keller46 N)
open DiagonalBar.Crossing.Two (Cocycle)
set_option maxRecDepth 4500


open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open Characteristic.Upper (Endk Retract)
universe w z
variable {J : Type w} {J' : Type z} [Fintype J] [Fintype J']
    {y w : J → I} {y' w' : J' → J₀} {a : Option I} {a' : Option J₀}
    (B : Blocks T b y w) (B' : Blocks U b' y' w')




variable {P₀ : C.SpaceOf → Prop} {Q₀ : C'.SpaceOf → Prop}
    (S₀ : C.Support P₀) (r₀ : Route (C.context P₀) (C'.context Q₀))
    (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)
local notation "tw" => (twistOdd C.ad W.order W.weight)

def supportedPair : (AdaptedPair.two tt).Embedding (C.context P₀).dg where
  obj i := ⟨AdaptedPair.object C.hb tt i,by
    cases i
    · rw [AdaptedPair.initial]; exact S₀.point
    · exact C.contains S₀ W⟩
  arrow := AdaptedPair.reducedPair C.hb tt

def evaluateTwo (z : Cocycle tw (-1)) (i : Bool) :
    (AdaptedPair.two tt).Hom i i 0 :=
  cls ((AdaptedPair.two tt).hom i i) 0 (Family.reducedCycle tt C.ad (if i then -1 else 0)
    ((source C.ad).bar.empty (-1) (z.atObj i)))

theorem evaluateTrue (z : Cocycle tw (-1)) :
    (C.supportedPair S₀ W).mapH true true (C.evaluateTwo W z true) =
      onH (AdaptedPair.move C.hb tt (-1) (-1)) 0 (C.evalTwist W z) := rfl

#print axioms supportedPair
#print axioms evaluateTrue
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
