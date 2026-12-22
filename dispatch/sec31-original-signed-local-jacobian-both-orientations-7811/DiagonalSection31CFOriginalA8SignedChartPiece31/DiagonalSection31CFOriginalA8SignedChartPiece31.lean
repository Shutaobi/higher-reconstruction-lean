import HigherReconstruction.DiagonalSection31CFOriginalA8ChartJacobian31
import Mathlib.MeasureTheory.Function.Jacobian

/-! A signed coordinate piece with either orientation. The sign corrects
the coefficient of the *same* pulled-back ordered harmonic top form.
This is a Euclidean change of variables, not a geometric integral
on the whole compactification or a Stokes formula. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped Classical

variable {b n : ℕ}

def cf31A8OrientedCoefficient
    (F : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : Chart ℝ b n → ℝ) (y : Chart ℝ b n) : ℝ :=
  if 0 ≤ (F y).det then a y else -a y

theorem cf31ActualA8_signedChartPiece31 (G : Graph b n)
    (s : Set (Chart ℝ b n)) (f : Chart ℝ b n → Chart ℝ b n)
    (F : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : Chart ℝ b n → ℝ)
    (hs : MeasurableSet s) (hf : Set.InjOn f s)
    (hd : ∀ y ∈ s, HasFDerivWithinAt f (F y) s y)
    (hread : ∀ y ∈ s, a y =
      cf31NormalizedA8WedgeEval G (f y) (fun j => F y (Pi.single j 1))) :
    (∫ x in f '' s, cf31AmbientNormalizedA8 G x ∂(actualRealSlotVolume31 b n)) =
      ∫ y in s, cf31A8OrientedCoefficient F a y ∂(actualRealSlotVolume31 b n) := by
  letI : Measure.IsAddHaarMeasure (actualRealSlotVolume31 b n) :=
    show MeasureTheory.Measure.IsAddHaarMeasure (volume : MeasureTheory.Measure (Slot b n → ℝ)) from
      isAddHaarMeasure_volume_pi (Slot b n)
  have hval : Set.EqOn (cf31A8OrientedCoefficient F a)
      (fun y => |(F y).det| • cf31AmbientNormalizedA8 G (f y)) s := by
    intro y hy
    change cf31A8OrientedCoefficient F a y = |(F y).det| • cf31AmbientNormalizedA8 G (f y)
    by_cases h : 0 ≤ (F y).det
    · rw [cf31A8OrientedCoefficient, if_pos h, hread y hy,
        cf31NormalizedA8Wedge_derivativeFrame31, abs_of_nonneg h, smul_eq_mul]
      exact mul_comm _ _
    · rw [cf31A8OrientedCoefficient, if_neg h, hread y hy,
        cf31NormalizedA8Wedge_derivativeFrame31, abs_of_neg (lt_of_not_ge h), smul_eq_mul]
      rw [neg_mul, mul_comm (cf31AmbientNormalizedA8 G (f y))]
  exact (integral_image_eq_integral_abs_det_fderiv_smul
    (actualRealSlotVolume31 b n) hs hd hf (cf31AmbientNormalizedA8 G)).trans
      (setIntegral_congr_fun hs hval.symm)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31ActualA8_signedChartPiece31
