import HigherReconstruction.PeifferSeriesFunctionalProjection21
import Mathlib.Data.Matrix.Mul

/-! The same finite matrices with scalars projected back along one
fixed linear functional. Only products having an already descended
factor are read. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} (ℓ : K →ₗ[k] k)

def literalFunctionalMatrix21 {U V : Type*} :
    Matrix U V (MvPowerSeries I K) →+ Matrix U V (MvPowerSeries I k) where
  toFun x a b := seriesFunctionalProjection21 ℓ (x a b)
  map_zero' := by ext a b : 1; exact map_zero (seriesFunctionalProjection21 (I:=I) ℓ)
  map_add' x y := by ext a b : 1; exact map_add (seriesFunctionalProjection21 (I:=I) ℓ) _ _

theorem literalFunctionalMatrix_apply21 {U V : Type*}
    (x : Matrix U V (MvPowerSeries I K)) (a : U) (b : V) :
    literalFunctionalMatrix21 ℓ x a b = seriesFunctionalProjection21 ℓ (x a b) := rfl

theorem literalFunctionalMatrix_map21 {U V : Type*} (hℓ : ℓ 1 = 1)
    (x : Matrix U V (MvPowerSeries I k)) :
    literalFunctionalMatrix21 ℓ (x.map (MvPowerSeries.map (algebraMap k K))) = x := by
  ext a b : 1
  exact seriesFunctionalProjection_map21 ℓ hℓ (x a b)

theorem literalFunctionalMatrix_mul_left21 {U V W : Type*} [Fintype V]
    (a : Matrix U V (MvPowerSeries I k)) (x : Matrix V W (MvPowerSeries I K)) :
    literalFunctionalMatrix21 ℓ (a.map (MvPowerSeries.map (algebraMap k K)) * x) =
      a * literalFunctionalMatrix21 ℓ x := by
  ext i j
  simp only [literalFunctionalMatrix_apply21, Matrix.mul_apply, map_sum, Matrix.map_apply,
    seriesFunctionalProjection_mul_left21]

theorem literalFunctionalMatrix_mul_right21 {U V W : Type*} [Fintype V]
    (x : Matrix U V (MvPowerSeries I K)) (a : Matrix V W (MvPowerSeries I k)) :
    literalFunctionalMatrix21 ℓ (x * a.map (MvPowerSeries.map (algebraMap k K))) =
      literalFunctionalMatrix21 ℓ x * a := by
  ext i j
  simp only [literalFunctionalMatrix_apply21, Matrix.mul_apply, map_sum, Matrix.map_apply,
    seriesFunctionalProjection_mul_right21]

#print axioms literalFunctionalMatrix_map21
#print axioms literalFunctionalMatrix_mul_left21
#print axioms literalFunctionalMatrix_mul_right21
end HigherReconstruction.PointRecovery.Morita.Z2
end
