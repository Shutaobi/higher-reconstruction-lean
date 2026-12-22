import HigherReconstruction.DiagonalSection31ActualRealChartDomain31
import HigherReconstruction.DiagonalBRTVOriginalCFPerEdgeNormalizedDensity31
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

/-- Ambient determinant in the true slots for the same printed graph;
the form is only used on the original measurable open configuration. -/
def cf31AmbientNormalizedA8 {b n : ℕ} (G : Graph b n) (x : Chart ℝ b n) : ℝ :=
  (Matrix.of (fun e j => printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e)
    / (2 * Real.pi))).det

theorem cf31AmbientNormalizedA8_pull {b n : ℕ} (G : Graph b n) (x : OpenChart ℝ b n) :
    cf31AmbientNormalizedA8 G x.val = printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x :=
  rfl

/-- An actual L¹ equivalence on the exact chart measure, not a claim
that the chart determinant is globally L¹ or that a compactification was built. -/
theorem cf31AmbientNormalizedA8_integrable_iff {b n : ℕ} (G : Graph b n) :
    IntegrableOn (cf31AmbientNormalizedA8 G) (actualRealChartDomain31 b n) (actualRealSlotVolume31 b n) ↔
      Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) :=
  integrableOn_iff_comap_subtypeVal (actualRealChartDomain_measurable31 b n)

#print axioms cf31AmbientNormalizedA8_pull
#print axioms cf31AmbientNormalizedA8_integrable_iff
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
