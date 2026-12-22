import HigherReconstruction.DiagonalGraphPair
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
namespace PairStep
variable {C} {𝒜 : Atlas.{u,v,ρ} C} {W : Potential k T} (Q : PairStep C 𝒜 W)
local notation "F₀" => (supportedPair C (supported C) W)

def atZero : Transfer 𝒜.groups C.smallValues :=
  (Q.r.inv Q.graph_bij).thenMap Q.l

theorem both (x : Q.middle.Rep) (i : Bool) :
    (𝒜.act (Q.r.run (-1) (Q.middle.classOf x))).val ((F₀).obj i) =
      (F₀).mapH i i (C.evaluateTwo W (Q.left x) i) := by
  rw [Q.toR,𝒜.value,Q.literalR]
  change _ = (F₀).mapH i i (Table.degreeZero (C.twoHead W (Q.left x) i))
  rw [Q.literalL]
  exact (seam_class F₀ (Q.middle.jet x) i).symm

theorem choose (x : 𝒜.groups.X (-1)) :
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (source C.ad).bar.cls (-1) (z.atObj false) = Q.atZero.run (-1) x ∧
      ∀ i : Bool, (𝒜.act x).val ((F₀).obj i) = (F₀).mapH i i (C.evaluateTwo W z i) := by
  obtain ⟨y,hy⟩ := Q.middle.onto ((Q.r.inv Q.graph_bij).run (-1) x)
  refine ⟨Q.left y,?_,?_⟩
  · rw [← Q.toL,hy]
    rfl
  · intro i
    have e := Q.both y i
    rw [hy,Q.r.after_inv] at e
    exact e

#print axioms both
#print axioms choose
end PairStep
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
