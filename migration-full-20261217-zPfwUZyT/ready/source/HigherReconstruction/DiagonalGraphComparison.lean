import HigherReconstruction.DiagonalGraphPairAction
import HigherReconstruction.DiagonalGraphTransfer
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




/-- The chosen Keller comparison along B₀ ↪ B; no silent
identification with the auxiliary contraction equivalence. -/
structure ReducedRestriction (C : Chart T b) where
  pull : Transfer (fullValues b) C.smallValues
  bij : Quasi (incl C.ad).f → pull.Bij

/-- §4.6(a,c,d) applied to the two inclusions of B₀. Their graph
bimodules are strictly isomorphic. No evaluation or nilpotence
assumption occurs in this comparison of the two composites. -/
def KellerComposition {𝒜 : Atlas.{u,v,ρ} C} (R : FullRestriction C 𝒜)
    (D : ReducedRestriction C) (Q : ∀ W, PairStep C 𝒜 W) : Prop :=
  ∀ W, Nonempty (C.smallIn.Iso (C.throughPair W)) →
    (∀ n, Function.Bijective ((C.colorIn W).push () () n)) →
    (∀ n, Function.Bijective (C.wholeIn.push () () n)) →
    ∀ x, (Q W).atZero.run (-1) x = D.pull.run (-1) (R.run.run (-1) x)

/-- The actual restriction formula, with the chosen algebra
comparison shown instead of an arbitrary replacement of that arrow. -/
def Along (Γ : Character C) (D : ReducedRestriction C) : Prop :=
  ∀ (W : Potential k T) (x : (fullSource b).bar.HH (-1)),
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (source C.ad).bar.cls (-1) (z.atObj false) = D.pull.run (-1) x ∧
      ∀ i : Bool, (Γ.act x).val ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i)

theorem along {𝒜 : Atlas.{u,v,ρ} C} (R : FullRestriction C 𝒜) (D : ReducedRestriction C)
    (Q : ∀ W, PairStep C 𝒜 W) (h : C.KellerComposition R D Q) :
    C.Along R.character D := by
  intro W x
  obtain ⟨z,hz,ez⟩ := (Q W).choose (R.lift.run (-1) x)
  refine ⟨z,?_,ez⟩
  rw [hz,h W ⟨C.agreement W⟩ (C.color_full W) C.whole_full,FullRestriction.lift,R.run.after_inv]

#print axioms KellerComposition
#print axioms along
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
