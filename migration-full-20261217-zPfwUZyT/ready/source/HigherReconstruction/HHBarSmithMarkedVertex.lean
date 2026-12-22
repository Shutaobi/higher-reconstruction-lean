import HigherReconstruction.HHBarSmithSourceGraph
import HigherReconstruction.HHBarSmithPackEnds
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
/-! Collapse arbitrary ordered cuts against the actual signed dg vertex. -/
def rhs (w : List T.S) : Plain k I :=
  ((cuts w).map fun p => vertex (squifferential T μ) (p.map (phi T μ))).sum

theorem rhs_nil : rhs T μ [] = 0 := by simp [rhs,vertex]

theorem rhs_nonempty {w : List T.S} (e : w ≠ []) :
    rhs T μ w = vertex (squifferential T μ) [phi T μ w] +
      chop w (fun l r => phi T μ l * parity (phi T μ r)) := by
  apply unary_pair w e
  · rintro l r (rfl|rfl) <;> simp [phi_zero]
  intro p hp
  have t := (cut_blocks hp).1
  match p with
  | [] => simp [vertex,Smith.Pack.pair]
  | [l] =>
    have z : l = w := by simpa using t
    subst l
    simp [Smith.Pack.pair]
  | [l,r] => simp [vertex,Smith.Pack.pair]
  | _::_::_::_ => simp [vertex,Smith.Pack.pair]

theorem rhs_twists (s : Unfold.Parity T.g T.g 1 μ) {w : List T.S} (e : w ≠ []) :
    rhs T μ w = chop w (fun l r => twist T μ l * parity (twist T μ r)) := by
  rw [chop_ends e _ (fun l r => phi T μ l * parity (phi T μ r)) (by simp [phi_zero])
    (by simp [phi_zero]) (by intro l r L R; simp [phi,L,R]),rhs_nonempty T μ e]
  congr 1
  change CompletedDiagonalOperators.delta (squifferential T μ) (parity (phi T μ w)) =
    squifferential T μ * parity (twist T μ w) + twist T μ w * parity (squifferential T μ)
  rw [CompletedDiagonalOperators.delta_apply,CompletedDiagonalOperators.parity_twice,
    twist_odd T s,sub_eq_add_neg,phi,if_neg e]
  exact congrArg (_ + ·) (mul_neg (twist T μ w) (squifferential T μ)).symm

end Tail
#print axioms Tail.rhs_twists
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
