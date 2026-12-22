import HigherReconstruction.DiagonalAngularStarRealAxis
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealTwo
open MeasureTheory
open RealAxis

abbrev pairVolume : MeasureTheory.Measure (ℝ × ℝ) := (volume : MeasureTheory.Measure ℝ).prod volume
abbrev finiteVolume : MeasureTheory.Measure (Fin 2 → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin 2 => (volume : MeasureTheory.Measure ℝ))
def pairKernel (z : ℝ × ℝ) : ℝ := cauchy z.1 * cauchy z.2
def collision : Set (ℝ × ℝ) := {z | z.1 = z.2}

theorem pairKernel_integrable : Integrable pairKernel pairVolume := by
  simpa only [pairKernel] using integrable_cauchy.mul_prod integrable_cauchy

theorem pairKernel_integral : (∫ z, pairKernel z ∂pairVolume) = (2 * Real.pi) ^ 2 := by
  unfold pairKernel
  rw [MeasureTheory.integral_prod_mul]
  change RealAxis.axis (cauchy (K := ℝ)) * RealAxis.axis (cauchy (K := ℝ)) = (2 * Real.pi) ^ 2
  rw [RealAxis.one_axis, pow_two]

theorem collision_measurable : MeasurableSet collision :=
  measurableSet_eq_fun measurable_fst measurable_snd

private theorem collision_section (x : ℝ) : Prod.mk x ⁻¹' collision = {x} := by
  ext y
  simp [collision, eq_comm]

theorem collision_null : pairVolume collision = 0 := by
  rw [MeasureTheory.Measure.prod_apply collision_measurable]
  simp only [collision_section, measure_singleton, lintegral_zero]

private theorem finite_pair :
    MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      finiteVolume pairVolume :=
  measurePreserving_finTwoArrow (volume : MeasureTheory.Measure ℝ)

theorem finite_kernel_integral :
    (∫ x : Fin 2 → ℝ, kernel x ∂finiteVolume) = (2 * Real.pi) ^ 2 := by
  calc
    _ = ∫ x : Fin 2 → ℝ, pairKernel (MeasurableEquiv.finTwoArrow x) ∂finiteVolume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        rw [kernel, Fin.prod_univ_two]
        rfl
    _ = ∫ z, pairKernel z ∂pairVolume := finite_pair.integral_comp' pairKernel
    _ = _ := pairKernel_integral

theorem finite_collision_null :
    finiteVolume {x : Fin 2 → ℝ | x 0 = x 1} = 0 := by
  change finiteVolume (MeasurableEquiv.finTwoArrow ⁻¹' collision) = 0
  rw [← MeasureTheory.Measure.map_apply MeasurableEquiv.finTwoArrow.measurable collision_measurable,
    finite_pair.map_eq, collision_null]

#print axioms pairKernel_integrable
#print axioms pairKernel_integral
#print axioms collision_null
#print axioms finite_kernel_integral
#print axioms finite_collision_null
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.RealTwo
end
