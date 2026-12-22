import HigherReconstruction.DiagonalAngularStarRealGroundChart

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

/-- Product Lebesgue measure restricted by the actual open chart subtype,
with no `(2π)^(-dim)` factor here. This includes every aerial arity. -/
def actualRealSlotVolume31 (b n : ℕ) : MeasureTheory.Measure (Chart ℝ b n) :=
  MeasureTheory.Measure.pi (fun _ : Slot b n => (volume : MeasureTheory.Measure ℝ))

def actualRealChartVolume31 (b n : ℕ) : MeasureTheory.Measure (OpenChart ℝ b n) :=
  MeasureTheory.Measure.comap (Subtype.val : OpenChart ℝ b n → Chart ℝ b n)
    (actualRealSlotVolume31 b n)

def actualRealChartIntegral31 (b n : ℕ) (f : OpenChart ℝ b n → ℝ) : ℝ :=
  ∫ x : OpenChart ℝ b n, f x ∂(actualRealChartVolume31 b n)

theorem actualRealChartVolume_ground31 (n : ℕ) :
    actualRealChartVolume31 0 n = RealGround.chartVolume n := rfl

theorem actualRealChartIntegral_zero31 (b n : ℕ) :
    actualRealChartIntegral31 b n 0 = 0 := by
  change (∫ _ : OpenChart ℝ b n, (0 : ℝ) ∂(actualRealChartVolume31 b n)) = 0
  rw [integral_zero]

theorem actualRealChartIntegral_neg31 (b n : ℕ) (f : OpenChart ℝ b n → ℝ) :
    actualRealChartIntegral31 b n (-f) = -actualRealChartIntegral31 b n f := by
  unfold actualRealChartIntegral31
  rw [integral_neg']

#print axioms actualRealChartVolume31
#print axioms actualRealChartVolume_ground31
#print axioms actualRealChartIntegral_zero31
#print axioms actualRealChartIntegral_neg31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
