import HigherReconstruction.DiagonalGraphPointWords
import HigherReconstruction.DiagonalGraphPairWords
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
namespace MatrixGraph
variable {C} (P : MatrixGraph.{u,v,ρ} C)

structure Words (P : MatrixGraph.{u,v,ρ} C) where
  loops : P.middle.Loops
  l : ∀ x, (frame C.ad).Taylor (P.left x) = loops.run x (.inl ())
  r : ∀ x, (fullFrame b).Taylor (P.right x) = loops.run x (.inr ())

namespace Words
variable {P} (U : P.Words) {A : Atlas.{u,v,ρ} C} {V : A.Loops} (R : PointWords C V)
    {W : Potential k T} (Q : PairWords C V W)
    {x : Q.middle.Rep} {y : P.middle.Rep}
    (e : U.loops.Pull Q.loops (C.graphSquare W) y x)

include e in
theorem same_left : P.left y = (Q.left x).atObj false := by
  apply (frame C.ad).Taylor_inj
  rw [U.l]
  exact (Terms.Along.unique (f:= (C.colorIn W).arrow.f () ())
    (e (.inl ())) (Q.literalL x false) (fun n => (C.color_full W n).injective))

include e in
theorem same_right : P.right y = R.rep (Q.right x) := by
  apply (fullFrame b).Taylor_inj
  rw [U.r]
  have h : V.run (Q.right x) C.Kpoint = Q.loops.run x (.inr C.Kpoint) :=
    Terms.Along.ident ((Q.literalR x) C.Kpoint)
  have d := R.literal (Q.right x)
  rw [h] at d
  exact Terms.Along.unique (f:= C.wholeIn.arrow.f () ()) (e (.inr ())) d
    (fun n => (C.whole_full n).injective)

theorem literal (h : V.StrictLift) (Q₀ : ∀ W, PairWords C V W)
    (g : ∀ W, U.loops.Restricts (Q₀ W).loops (C.graphSquare W)) :
    P.Literal (R.full h) (fun W => (Q₀ W).step) := by
  intro W b x
  obtain ⟨y,hy⟩ := g W b x
  exact ⟨y,U.same_left (Q₀ W) hy,U.same_right R (Q₀ W) hy⟩

#print axioms same_left
#print axioms same_right
#print axioms literal
end Words
end MatrixGraph
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
