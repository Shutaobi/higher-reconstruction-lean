import HigherReconstruction.DiagonalWalkChart
import HigherReconstruction.DiagonalPaintMono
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
set_option maxHeartbeats 490000
set_option maxRecDepth 6200

open PointRecovery.Morita.Terms (Inputs Output)
open DiagonalBar.Paint
variable (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)
local notation "tw" => (twistOdd C.ad W.order W.weight)
local notation "tb" => (AdaptedPair.two tt)

/-- The actual four homogeneous matrix spaces, including mixed maps,
with differentials relative to the two independent twists. -/
def paints : Palette tb tw (-1) where
  enc _ _ := (frame C.ad).encode
  grade a := (frame C.ad).grade a
  inj _ _ := (frame C.ad).injective
  onto _ _ _ _ h := (frame C.ad).onto h
  mul h a b := (frame C.ad).mul h a b
  deriv {i j p} a := by
    apply MatrixBar.injective
    have h := differential C.ad W.order W.weight i j (-1) ((frame C.ad).grade a)
    rw [frame_decode] at h
    exact (frame_decode C.ad (n:=p+1) (((tb).hom i j).d p a)).trans h


theorem pairAlong (c : Cycle tb 0) (i : Bool) :
    Terms.Along (C.colorAt W i)
      ((frame C.ad).Taylor (((C.paints W).cocycle c).atObj i)) (c.output i) :=
  (C.paints W).colorAlong (frame C.ad) i (C.colorAt W i) (fun _ _ => rfl) c

/-- Basis extension, including the signs at both ends and at every mixed face.
No cohomology comparison, Morita theorem or finiteness of the basis is used. -/
theorem pairRead : C.PairRead W :=
  fun c => ⟨(C.paints W).cocycle c,C.pairAlong W c⟩

#print axioms paints
#print axioms pairAlong
#print axioms pairRead
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
