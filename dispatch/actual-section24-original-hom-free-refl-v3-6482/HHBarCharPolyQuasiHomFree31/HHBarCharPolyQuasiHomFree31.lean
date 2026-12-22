import HigherReconstruction.HHBarCharPolyQuasi
import HigherReconstruction.HHBarCharPolynomialModuleBasis31
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! Degreewise freeness of the actual original polynomial Hom complex.
This does not claim projectivity of its cycles or cofibrancy of the complex. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.K.Polys

universe u v w
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} {ι : Type w}

local instance originalPolynomialInfinite31 {K : Type*} [Field K] [CharZero K] : Infinite K :=
  Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

def originalPolynomialHomBasis31 (M : Omission T b) (i j : Bool) (S : Finset I)
    (h : S ⊆ T) (n : ℤ) (v : Module.Basis ι k (space k S n)) :
    Module.Basis ι (_root_.Polynomial k) ((M.morphisms i j S h).X n) :=
  (polynomialModuleBasis31 v).map (identify k S n)

theorem originalPolynomialHomBasis_apply31 (M : Omission T b) (i j : Bool)
    (S : Finset I) (h : S ⊆ T) (n : ℤ) (v : Module.Basis ι k (space k S n)) (a : ι) :
    M.originalPolynomialHomBasis31 i j S h n v a =
      identify k S n (PolynomialModule.single k 0 (v a)) := by
  rw [originalPolynomialHomBasis31, Module.Basis.map_apply, polynomialModuleBasis_apply31]
  rfl

theorem originalPolynomialHomFree31 (M : Omission T b) (i j : Bool)
    (S : Finset I) (h : S ⊆ T) (n : ℤ) :
    Module.Free (_root_.Polynomial k) ((M.morphisms i j S h).X n) :=
  Module.Free.of_basis (M.originalPolynomialHomBasis31 i j S h n
    (Module.Basis.ofVectorSpace k (space k S n)))

#print axioms originalPolynomialHomBasis_apply31
#print axioms originalPolynomialHomFree31
end HigherReconstruction.Characteristic.K.Axis.Omission
