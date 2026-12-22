import HigherReconstruction.HHBarSmithMarkedMaster
import HigherReconstruction.HHBarSmithMarkedVertex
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

namespace Tail
open KoszulModel (Plain)
open KoszulModel.SmithPi (End₀ E₀)
open Smith.Pack
open scoped Classical
variable {α β : I →₀ ℕ}
variable (T : Palette k I) (μ : List T.S → Letters k T.S)
/-! The geometric identities are consequences, not model inputs.
No potential extra term survives any positive input arity. -/
theorem lhs_nil : lhs T μ [] = 0 := by
  rw [lhs]
  change ([] : List (Plain k I)).sum = 0
  rfl

theorem square {h : P k I} (m0 : μ [] = 0) (s : T.Super μ) (p : T.Potential μ h) :
    squifferential T μ * squifferential T μ = CompletedDiagonalOperators.scalar h := by
  have z := (master T μ m0 s p []).symm
  rw [lhs_nil,total,chop_nil,if_pos rfl] at z
  change squifferential T μ * parity (squifferential T μ) +
    CompletedDiagonalOperators.scalar h = 0 at z
  rw [twist_odd T s.grade] at z
  have e : squifferential T μ * (-squifferential T μ) =
      -(squifferential T μ * squifferential T μ) := mul_neg (squifferential T μ) (squifferential T μ)
  rw [e,neg_add_eq_zero] at z
  exact z

theorem chain {h : P k I} (m0 : μ [] = 0) (s : T.Super μ) (p : T.Potential μ h)
    (w : List T.S) : lhs T μ w = rhs T μ w := by
  by_cases e : w = []
  · subst w
    rw [lhs_nil,rhs_nil]
  · rw [master T μ m0 s p,if_neg e,add_zero,rhs_twists T μ s.grade e]
    rfl

theorem relations {h : P k I} (m0 : μ [] = 0) (s : T.Super μ) (p : T.Potential μ h) :
    Relations T h μ := ⟨square T μ m0 s p,chain T μ m0 s p⟩

end Tail
#print axioms Tail.square
#print axioms Tail.chain
#print axioms Tail.relations
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
