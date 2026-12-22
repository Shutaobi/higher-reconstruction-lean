import HigherReconstruction.DiagonalSection31CFOriginalA8ChartJacobian31
import HigherReconstruction.DiagonalSection31ActualRealPrintedA8Weight31
import Mathlib.MeasureTheory.Function.Jacobian

/-! One piece of a published oriented compact chart, written on the
same real coordinate space as the original first-aerial chart. The map
f goes from compact chart coordinates to the first-aerial coordinates.
The read of its top form is on the actual derivative frame. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped Classical

variable {b n : ℕ}

theorem cf31ActualA8_orientedChartPiece31 (G : Graph b n)
    (s : Set (Chart ℝ b n)) (f : Chart ℝ b n → Chart ℝ b n)
    (F : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n) (a : Chart ℝ b n → ℝ)
    (hs : MeasurableSet s) (hf : Set.InjOn f s)
    (hd : ∀ y ∈ s, HasFDerivWithinAt f (F y) s y)
    (hpos : ∀ y ∈ s, 0 < (F y).det)
    (hread : ∀ y ∈ s, a y =
      cf31NormalizedA8WedgeEval G (f y) (fun j => F y (Pi.single j 1)))
    (hL : IntegrableOn a s (actualRealSlotVolume31 b n)) :
    IntegrableOn (cf31AmbientNormalizedA8 G) (f '' s) (actualRealSlotVolume31 b n) ∧
      (∫ x in f '' s, cf31AmbientNormalizedA8 G x ∂(actualRealSlotVolume31 b n)) =
        ∫ y in s, a y ∂(actualRealSlotVolume31 b n) := by
  letI : Measure.IsAddHaarMeasure (actualRealSlotVolume31 b n) :=
    show MeasureTheory.Measure.IsAddHaarMeasure (volume : MeasureTheory.Measure (Slot b n → ℝ)) from
      isAddHaarMeasure_volume_pi (Slot b n)
  have hval : Set.EqOn a
      (fun y => |(F y).det| • cf31AmbientNormalizedA8 G (f y)) s := by
    intro y hy
    change a y = |(F y).det| • cf31AmbientNormalizedA8 G (f y)
    rw [hread y hy, cf31NormalizedA8Wedge_derivativeFrame31, abs_of_pos (hpos y hy), smul_eq_mul]
    exact mul_comm _ _
  refine ⟨(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (actualRealSlotVolume31 b n) hs hd hf (cf31AmbientNormalizedA8 G)).2
      (hL.congr_fun hval hs), ?_⟩
  exact (integral_image_eq_integral_abs_det_fderiv_smul
    (actualRealSlotVolume31 b n) hs hd hf (cf31AmbientNormalizedA8 G)).trans
      (setIntegral_congr_fun hs hval.symm)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31ActualA8_orientedChartPiece31
