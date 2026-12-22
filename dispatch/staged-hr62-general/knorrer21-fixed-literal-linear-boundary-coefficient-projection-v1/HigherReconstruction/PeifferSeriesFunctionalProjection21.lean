import HigherReconstruction.PeifferCountSeries
import HigherReconstruction.PeifferJetCommon

/-! Apply a field-linear functional coefficientwise to the actual
formal series. It commutes with multiplication by a descended
series because every convolution coefficient is a finite sum. It
need not preserve products of two arbitrary extended series. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {I : Type w} (ℓ : K →ₗ[k] k)

def seriesFunctionalProjection21 : MvPowerSeries I K →+ MvPowerSeries I k where
  toFun f := fun d => ℓ (coeff d f)
  map_zero' := MvPowerSeries.ext fun d => by
    change ℓ (coeff d (0 : MvPowerSeries I K)) = coeff d (0 : MvPowerSeries I k)
    simp only [map_zero]
  map_add' f g := MvPowerSeries.ext fun d => by
    change ℓ (coeff d (f+g)) = coeff d
      ((fun m => ℓ (coeff m f) : MvPowerSeries I k) +
       (fun m => ℓ (coeff m g) : MvPowerSeries I k))
    simp only [map_add]
    rfl

theorem seriesFunctionalProjection_coeff21 (f : MvPowerSeries I K) (d : I →₀ ℕ) :
    coeff d (seriesFunctionalProjection21 ℓ f) = ℓ (coeff d f) := rfl

theorem seriesFunctionalProjection_map21 (hℓ : ℓ 1 = 1) (f : MvPowerSeries I k) :
    seriesFunctionalProjection21 ℓ (MvPowerSeries.map (algebraMap k K) f) = f := by
  apply MvPowerSeries.ext
  intro d
  rw [seriesFunctionalProjection_coeff21, coeff_map, Algebra.algebraMap_eq_smul_one,
    map_smul, hℓ, smul_eq_mul, mul_one]

theorem seriesFunctionalProjection_mul_left21 (a : MvPowerSeries I k) (f : MvPowerSeries I K) :
    seriesFunctionalProjection21 ℓ (MvPowerSeries.map (algebraMap k K) a * f) =
      a * seriesFunctionalProjection21 ℓ f := by
  classical
  apply MvPowerSeries.ext
  intro d
  rw [seriesFunctionalProjection_coeff21, coeff_mul, coeff_mul, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_map, seriesFunctionalProjection_coeff21]
  calc
    _ = ℓ ((coeff s.1 a) • (coeff s.2 f)) :=
      congrArg ℓ (Algebra.smul_def (coeff s.1 a) (coeff s.2 f)).symm
    _ = _ := (map_smul ℓ _ _).trans (smul_eq_mul _ _)

theorem seriesFunctionalProjection_mul_right21 (a : MvPowerSeries I k) (f : MvPowerSeries I K) :
    seriesFunctionalProjection21 ℓ (f * MvPowerSeries.map (algebraMap k K) a) =
      seriesFunctionalProjection21 ℓ f * a := by
  rw [mul_comm f, seriesFunctionalProjection_mul_left21, mul_comm]

#print axioms seriesFunctionalProjection_coeff21
#print axioms seriesFunctionalProjection_map21
#print axioms seriesFunctionalProjection_mul_left21
#print axioms seriesFunctionalProjection_mul_right21
end HigherReconstruction.ContactDescent.Small
end
