import HigherReconstruction.DiagonalGraphMatrixStep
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




namespace MatrixGraph
variable {C} (P : MatrixGraph.{u,v,ρ} C)
    {𝒜 : Atlas.{u,v,ρ} C} (R : FullRestriction C 𝒜) (Q : ∀ W, PairStep C 𝒜 W)

/-- The single piece of raw restriction data for a strict full
embedding of triangular dg categories. Only the two monochrome
words in a restriction are specified. There is no comparison of
HH classes, no twist action, and no compatibility with centers in
this input. -/
def Literal : Prop :=
  ∀ W, (∀ x y n, Function.Bijective ((C.graphSquare W).push x y n)) →
    ∀ x : (Q W).middle.Rep, ∃ y : P.middle.Rep,
      P.left y = ((Q W).left x).atObj false ∧ P.right y = R.rep ((Q W).right x)

theorem compose (d : P.Literal R Q) : C.KellerComposition R P.reduced Q := by
  intro W _ _ _ a
  obtain ⟨x,hx⟩ := (Q W).middle.onto (((Q W).r.inv (Q W).graph_bij).run (-1) a)
  obtain ⟨y,l,r⟩ := d W (C.graph_full W) x
  have e := P.same_class y
  rw [l,r,← (Q W).toL,← R.induces,← (Q W).toR,hx,(Q W).r.after_inv] at e
  exact e.symm

#print axioms compose
end MatrixGraph
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
