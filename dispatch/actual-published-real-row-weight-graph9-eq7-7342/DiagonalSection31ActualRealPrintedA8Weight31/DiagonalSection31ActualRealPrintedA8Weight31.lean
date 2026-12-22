import HigherReconstruction.DiagonalSection31ActualRealPrintedWeight31
import HigherReconstruction.DiagonalBRTVOriginalCFPerEdgeNormalizedDensity31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

/-- Putting the published factor `1/(2π)` in each edge form gives
exactly the original real angle weight, on the unchanged open chart. -/
theorem actualRealAnalytic_printedA8Weight31 {b n : ℕ} (G : Graph b n) :
    (actualRealAnalytic31.volumes b n).weight G =
      ∫ x : OpenChart ℝ b n, printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x
        ∂(actualRealChartVolume31 b n) := by
  rw [actualRealAnalytic_printedWeight31]
  simp_rw [printedCFPerEdgeNormalizedDensity_eq31]
  simp only [div_eq_mul_inv, integral_mul_const]

#print axioms actualRealAnalytic_printedA8Weight31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
