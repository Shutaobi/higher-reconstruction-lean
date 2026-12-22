import HigherReconstruction.HHBarSmithPiBase
import HigherReconstruction.HHBarAtOneComparison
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

/-! Literally specialize the *source* periodic exterior algebra at u=1.
The section forgets no coefficients on unshifted words; we do not
presume that this is a quotient by a chosen period in the comparison. -/
open LaurentEvaluateOne
open KoszulModel.SmithPi (E₀)
namespace Palette

def down (k I : Type*) [Field k] : Exterior k I →ₗ[k] E₀ k I where
  toFun := extChange (evalOne k).toRingHom I
  map_add' := map_add _
  map_smul' a x := by
    rw [← IsScalarTower.algebraMap_smul (Periodic k) a x,ext_smul]
    change (evalOne k) (algebraMap k (Periodic k) a) • _ = a • _
    rw [AlgHom.commutes]
    rfl

def up (k I : Type*) [Field k] : E₀ k I →ₗ[k] Exterior k I where
  toFun := extChange (algebraMap k (Periodic k)) I
  map_add' := map_add _
  map_smul' a x := by
    rw [ext_smul]
    exact IsScalarTower.algebraMap_smul (Periodic k) a _

theorem down_up (x : E₀ k I) : down k I (up k I x) = x := by
  change extChange (evalOne k).toRingHom I (extChange (algebraMap k (Periodic k)) I x) = x
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [ext_scalar,ext_scalar]
    change algebraMap k _ (evalOne k (algebraMap k (Periodic k) r)) = _
    rw [AlgHom.commutes]
    rfl
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | ι_mul x v hx =>
    rw [map_mul,map_mul,hx,ext_generators,ext_generators]
    apply congrArg (· * x)
    apply congrArg (ExteriorAlgebra.ι k)
    funext i
    exact (evalOne k).commutes (v i)

theorem up_down_theta (i : I) : up k I (down k I (theta k i)) = theta k i := by
  change extChange (algebraMap k (Periodic k)) I
    (extChange (evalOne k).toRingHom I (theta k i)) = _
  rw [theta,ext_generators,ext_generators]
  apply congrArg (ExteriorAlgebra.ι (Periodic k))
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,map_one,map_one]
  · simp [Pi.single_eq_of_ne h]

theorem up_down_word (v : List I) : up k I (down k I (wedge k v)) = wedge k v := by
  induction v with
  | nil =>
    change extChange (algebraMap k (Periodic k)) I (extChange (evalOne k).toRingHom I 1) = 1
    rw [map_one,map_one]
  | cons i v h =>
    rw [wedge_cons]
    change extChange (algebraMap k (Periodic k)) I
      (extChange (evalOne k).toRingHom I (theta k i*wedge k v)) = _
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) (up_down_theta i) h

theorem down_smul (n : ℤ) (x : Exterior k I) :
    down k I (period k n • x) = down k I x := by
  change extChange (evalOne k).toRingHom I (period k n • x) = _
  rw [ext_smul]
  change evalOne k (AddMonoidAlgebra.single n 1) • down k I x = _
  rw [evalOne_single,one_smul]
end Palette

#print axioms Palette.down_up
#print axioms Palette.up_down_word
#print axioms Palette.down_smul
end Monomial
end Unary
end HExt
end HigherReconstruction.Characteristic.K
