import HigherReconstruction.HHBarSmithPiProjected
import HigherReconstruction.HHBarSmithLeadFiltration
import HigherReconstruction.HHBarSmithLeadLower
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Intrinsic
namespace Unary
universe w'
variable {X Y : Type*} [Ring X] [Ring Y] [Module k X] [Module k Y]
    {a b c : ℕ} {x y z : X}
set_option linter.unusedSectionVars false

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.Unfold
namespace Monomial
variable [CharZero k]

/-! An explicit sufficient input for (19): modulo lower exterior
degree, F₁(a) evaluated at 0 on the unit agrees with a. No
invertibility, comparison on cohomology, or choice of period is assumed. -/
open KoszulModel (Direct firstMatrix)
open KoszulModel.SmithPi (project reduce)
namespace Graph
variable {T : Palette k I} {b : I → MvPowerSeries I k} {μ : List T.S → Letters k T.S}

def Leading (u : Direct b T.g μ) : Prop :=
  ∀ i : T.S, reduce k I (u.F [i]) 1 - Palette.down k I i.val ∈ Palette.below k I (T.size i)

def tested (u : Direct b T.g μ) : Letters k T.S →ₗ[k] Letters k T.S :=
  T.decode.comp ((project k I).comp (firstMatrix u.F))

theorem tested_single (u : Direct b T.g μ) (i : T.S) :
    tested u (Finsupp.single i 1) = T.decode (reduce k I (u.F [i]) 1) := by
  rw [tested,LinearMap.comp_apply,LinearMap.comp_apply,KoszulModel.firstMatrix_one]
  rfl

theorem Leading.test {u : Direct b T.g μ} (h : Leading u) :
    Lower.Leading T.size (tested u) := by
  intro i j hj
  by_contra! e
  have t := (T.below_decode _ _).mp (h i) j e
  rw [map_sub,T.decode_word,← tested_single] at t
  exact Finsupp.mem_support_iff.mp hj t

theorem Leading.bijective {u : Direct b T.g μ} (h : Leading u) :
    Function.Bijective ((project k I).comp (firstMatrix u.F)) := by
  have r : Function.Bijective (tested u) := Lower.invert _ _ h.test
  have e : ((project k I).comp (firstMatrix u.F)) =
      T.evaluation.toLinearMap.comp (tested u) := by
    apply LinearMap.ext
    intro x
    exact (T.evaluation.apply_symm_apply _).symm
  rw [e]
  exact T.evaluation.bijective.comp r

theorem Leading.quasi {u : Direct b T.g μ} (h : Leading u)
    (hb : ∀ i, constantCoeff (b i) = 0) (z : ∀ i, μ [i] = 0) :
    KoszulModel.MatrixQuasi b u.F :=
  (KoszulModel.SmithPi.ofTriangle hb u z h.bijective).quasi

end Graph

#print axioms Graph.Leading.test
#print axioms Graph.Leading.bijective
#print axioms Graph.Leading.quasi
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
