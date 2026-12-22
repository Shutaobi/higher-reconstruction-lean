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


variable (W : Potential k T)
local notation "tt" => (deform C.ad W.order W.weight)
local notation "tw" => (twistOdd C.ad W.order W.weight)
local notation "F₀" => (supportedPair C (supported C) W)

abbrev pairTable : PointRecovery.Morita.Category.{u,max u v,0} k :=
  ⟨Bool,AdaptedPair.two tt⟩

abbrev attached : PointRecovery.Morita.Category.{u,max u v,(max u v)+1} k :=
  attach (C:=C.pairTable W) (D:=C.geometry) F₀

def falseInto : (Table.single (algebra C.ad)).Embedding (C.attached W).dg :=
  (C.colorIn W).combine (Table.Graph.left F₀)

theorem false_full : Total (C.falseInto W) := fun _ _ => C.color_full W

def pairLeft : FullMap (C.falseInto W) (C.false_full W)
    (Pₛ.small.atCat (solo (algebra C.ad))) (Pₛ.large.atCat (C.attached W)) :=
  Pₛ.across (C:=solo (algebra C.ad)) (D:=C.attached W) (C.falseInto W) (C.false_full W)

def pairRight : FullMap (Table.Graph.right F₀) (right_total _)
    (Pₛ.large.atCat C.geometry) (Pₛ.large.atCat (C.attached W)) :=
  Pₛ.large.restrict (C:=C.geometry) (D:=C.attached W) _ _

theorem pairRight_bij : (C.pairRight Pₛ W).run.Bij :=
  Pₛ.quasi (C:=C.pairTable W) (D:=C.geometry) F₀

/-- Conversion between the composable-word presentation and the
two-color homogeneous basis presentation. No HH classes occur. -/
def PairRead : Prop :=
  ∀ x : Cycle (AdaptedPair.two tt) 0, ∃ z : Cocycle tw (-1),
    ∀ i, Terms.Along (C.colorAt W i) ((frame C.ad).Taylor (z.atObj i)) (x.output i)

theorem read_attached (h : C.PairRead W) (x : Cycle (C.attached W).dg 0) :
    ∃ z : Cocycle tw (-1), ∀ i, Terms.Along (C.colorAt W i)
      ((frame C.ad).Taylor (z.atObj i)) (x.output (.inl i)) := by
  obtain ⟨z,hz⟩ := h (Cycle.restrict (left_total F₀) x)
  refine ⟨z,fun i => ?_⟩
  have e : (Cycle.restrict (left_total F₀) x).output i = x.output (.inl i) :=
    Terms.Along.ident (Cycle.restrict_output (left_total F₀) x i)
  rw [← e]
  exact hz i

#print axioms false_full
#print axioms pairRight_bij
#print axioms read_attached
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
