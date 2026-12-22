import HigherReconstruction.DiagonalSection31CFOriginalA8ChartJacobian31
import HigherReconstruction.DiagonalSection31CFActualA8DensityMeasurable31
import Mathlib.MeasureTheory.Function.Jacobian

/-! The original A.8 local *absolute* integrability proof needs no
orientation of the coordinate frame. This handles, for example, the
right endpoint of the real lower eyelid in its ordinary nonnegative
inward coordinate. Signed chart integration remains a different
statement. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped Classical

variable {b n : ℕ}

theorem cf31ActualA8_chartPieceIntegrableOfDerivativeFrame31 (G : Graph b n)
    (s : Set (Chart ℝ b n)) (f : Chart ℝ b n → Chart ℝ b n)
    (F : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (a : Chart ℝ b n → ℝ)
    (hs : MeasurableSet s) (hf : Set.InjOn f s)
    (hd : ∀ y ∈ s, HasFDerivWithinAt f (F y) s y)
    (hread : ∀ y ∈ s, a y =
      cf31NormalizedA8WedgeEval G (f y) (fun j => F y (Pi.single j 1)))
    (hL : IntegrableOn a s (actualRealSlotVolume31 b n)) :
    IntegrableOn (cf31AmbientNormalizedA8 G) (f '' s) (actualRealSlotVolume31 b n) := by
  let μ := actualRealSlotVolume31 b n
  let D := cf31AmbientNormalizedA8 G
  letI : MeasureTheory.Measure.IsAddHaarMeasure μ :=
    show MeasureTheory.Measure.IsAddHaarMeasure (volume : MeasureTheory.Measure (Slot b n → ℝ)) from
      isAddHaarMeasure_volume_pi (Slot b n)
  have hval : Set.EqOn (fun y => ‖a y‖)
      (fun y => |(F y).det| • ‖D (f y)‖) s := by
    intro y hy
    change ‖a y‖ = |(F y).det| • ‖D (f y)‖
    rw [hread y hy, cf31NormalizedA8Wedge_derivativeFrame31, ← Real.norm_eq_abs (F y).det]
    exact (norm_mul (D (f y)) (F y).det).trans (mul_comm _ _)
  have hLnorm : IntegrableOn (fun y => ‖a y‖) s μ := (hL : Integrable a (μ.restrict s)).norm
  have hn : IntegrableOn (fun x => ‖D x‖) (f '' s) μ :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hs hd hf
      (fun x => ‖D x‖)).2 (hLnorm.congr_fun hval hs)
  have hD : AEStronglyMeasurable D (μ.restrict (f '' s)) :=
    (cf31AmbientNormalizedA8_measurable G).aestronglyMeasurable
  exact (integrable_norm_iff hD).1 hn

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31ActualA8_chartPieceIntegrableOfDerivativeFrame31
