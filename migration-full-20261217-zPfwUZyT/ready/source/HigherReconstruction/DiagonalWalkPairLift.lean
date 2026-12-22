import HigherReconstruction.DiagonalWalkPair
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


variable (W : Potential k T) (D₀ : C.smallFrame Pₛ)
local notation "F₀" => (supportedPair C (supported C) W)
local notation "tw" => (twistOdd C.ad W.order W.weight)

theorem read_left (x : Cycle (C.attached W).dg 0) (z : Cocycle tw (-1))
    (e : Terms.Along (C.colorAt W false)
      ((frame C.ad).Taylor (z.atObj false)) (x.output (.inl false))) :
    (D₀.via (C.pairLeft Pₛ W)).run (-1) ((Pₛ.large.atCat (C.attached W)).cls x) =
      (source C.ad).bar.cls (-1) (z.atObj false) := by
  rw [D₀.via_class]
  apply congrArg ((source C.ad).bar.cls (-1))
  apply (frame C.ad).Taylor_inj
  exact Terms.Along.unique (D₀.along _ (C.false_full W) x) e
    (fun n => (C.color_full W n).injective)

def pathPair (h : C.PairRead W) :
    PairWords C (Pₛ.large.atCat C.geometry).loops W where
  middle := (Pₛ.large.atCat (C.attached W)).reading
  loops := (Pₛ.large.atCat (C.attached W)).loops
  l := D₀.via (C.pairLeft Pₛ W)
  r := (C.pairRight Pₛ W).run
  left x := (C.read_attached W h x.down).choose
  right := (Pₛ.large.atCat C.geometry).pullRep
    (Pₛ.large.atCat (C.attached W)) _ (right_total F₀)
  literalL x := (C.read_attached W h x.down).choose_spec
  literalR := (Pₛ.large.atCat C.geometry).pull
    (Pₛ.large.atCat (C.attached W)) _ (right_total F₀)
  toL x := C.read_left Pₛ W D₀ _ _ ((C.read_attached W h x.down).choose_spec false)
  toR x := (C.pairRight Pₛ W).induces x.down
  graph_bij := C.pairRight_bij Pₛ W

#print axioms read_left
#print axioms pathPair
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
