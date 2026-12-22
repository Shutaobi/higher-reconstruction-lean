import HigherReconstruction.HHBarCharMixedPair
import HigherReconstruction.HHBarCharSpliceConclusion
import HigherReconstruction.DiagonalCrossAmbient

/-!
§2.4 to the actual §2.5 input, TeX 807–833 and 853–864.
The relative side is evaluated by Family.evaluation. The ambient side
uses the independent crossing formula C.specialized_eval. Only the
original ambient restriction at object zero is matched, not equality of
arbitrarily chosen mixed cochains or an unrestricted base-change claim.
-/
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
variable {W : Potential k T} {L₀ : D₀} (P₀ : PairRestriction C M W L₀)

open DiagonalBar.Prism (Extends fiber)
open DiagonalBar.MixedSpecialization (pair_at)
local instance mixedInfinite {K : Type*} [Field K] [CharZero K] : Infinite K :=
  Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

local notation "ω" => (twistOdd C.ad W.order W.weight)
local notation "Mₜ" => (deform C.ad W.order W.weight)

theorem mixed_ambient_evaluation (a : A.HH (-1))
    (z : DiagonalBar.Prism.Relative ω (-1))
    (hz : Extends z ((source C.ad).bar.cls (-1) ((P₀.pair a).atObj false))) :
    C.evalTwist W (DiagonalBar.MixedSpecialization.pair z (-1)) = C.evalTwist W (P₀.pair a) := by
  calc
    _ = Family.atTwist Mₜ C.ad (-1) (-1) ((source C.ad).bar.chi (-1)
        (Family.changeBy C.ad W.order W.weight
          ((source C.ad).bar.cls (-1) ((P₀.pair a).atObj false)) (-1))) := by
      unfold evalTwist
      rw [pair_at]
      exact Family.evaluation C.ad W.order W.weight z _ hz (-1)
    _ = _ := by rw [C.specialized_eval,C.transform_eq]; rfl

/-- The actual target coordinate, pulled through the pre-existing Keller
comparison, admits a single relative lift whose scalar pair restricts
to both original fiber cycles, and whose t = −1 value agrees with the
ambient action on the image of the twist. -/
theorem mixed_coordinate (i : J₀) :
    ∃ z : DiagonalBar.Prism.Relative ω (-1),
      Extends z (pull C.ad M N hM hN (-1) (Vector.z b' i)) ∧
      (∀ t : k, (source C.ad).bar.cls (-1) ((DiagonalBar.MixedSpecialization.pair z t).atObj false) =
          pull C.ad M N hM hN (-1) (Vector.z b' i)) ∧
      (∀ (t : k) (j : Bool), (DiagonalBar.MixedSpecialization.pair z t).atObj j = fiber z j t) ∧
      C.evalTwist W (DiagonalBar.MixedSpecialization.pair z (-1)) =
        C.evalTwist W (P₀.pair ((N.equ hN (-1)).symm (Vector.z b' i))) ∧
      (A.action ((N.equ hN (-1)).symm (Vector.z b' i))).value L₀ =
        P₀.identify (C.evalTwist W (DiagonalBar.MixedSpecialization.pair z (-1))) := by
  let a := (N.equ hN (-1)).symm (Vector.z b' i)
  obtain ⟨z,hz,h⟩ := Family.extension24 C.ad W.order W.weight
    (pull C.ad M N hM hN (-1) (Vector.z b' i))
  have b₀ : Extends z ((source C.ad).bar.cls (-1) ((P₀.pair a).atObj false)) := by
    unfold a
    rw [C.pull_pair M N hM hN P₀]
    exact hz
  have e := C.mixed_ambient_evaluation M P₀ a z b₀
  refine ⟨z,hz,fun t => ?_,pair_at z,e,?_⟩
  · rw [pair_at]
    exact h t
  · exact (P₀.eval a).trans (congrArg P₀.identify e.symm)

#print axioms mixed_ambient_evaluation
#print axioms mixed_coordinate
end Chart
end FirstJet
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
end
