import HigherReconstruction.DiagonalSection31CFActualOpenA8IntegrableRead31
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Absolute mass of the same actual A.8 wedge on the normalized open
configuration. Its finiteness is equivalent to absolute convergence
once the coefficient is measurable. The compactification, its measure
and its Stokes identities are not supplied by this file. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

def cf31ActualOpenA8AbsoluteMeasure {b n : ℕ} (G : Graph b n) :
    MeasureTheory.Measure (OpenChart ℝ b n) :=
  (actualRealChartVolume31 b n).withDensity
    (fun x => ‖printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x‖ₑ)

theorem cf31ActualOpenA8AbsoluteMeasure_apply {b n : ℕ} (G : Graph b n)
    {s : Set (OpenChart ℝ b n)} (hs : MeasurableSet s) :
    cf31ActualOpenA8AbsoluteMeasure G s =
      ∫⁻ x in s, ‖printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x‖ₑ
        ∂(actualRealChartVolume31 b n) := by
  unfold cf31ActualOpenA8AbsoluteMeasure
  rw [withDensity_apply _ hs]

theorem cf31ActualOpenA8AbsoluteMeasure_univ {b n : ℕ} (G : Graph b n) :
    cf31ActualOpenA8AbsoluteMeasure G Set.univ =
      ∫⁻ x, ‖printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x‖ₑ
        ∂(actualRealChartVolume31 b n) := by
  rw [cf31ActualOpenA8AbsoluteMeasure_apply G MeasurableSet.univ, Measure.restrict_univ]

theorem cf31ActualOpenA8_integrable_iff_finiteAbsoluteMass {b n : ℕ} (G : Graph b n)
    (hm : AEStronglyMeasurable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G)
      (actualRealChartVolume31 b n)) :
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) (actualRealChartVolume31 b n) ↔
      cf31ActualOpenA8AbsoluteMeasure G Set.univ < ⊤ := by
  rw [cf31ActualOpenA8AbsoluteMeasure_univ G]
  constructor
  · intro h
    exact hasFiniteIntegral_iff_enorm.mp h.2
  · intro h
    exact ⟨hm, hasFiniteIntegral_iff_enorm.mpr h⟩

#print axioms cf31ActualOpenA8AbsoluteMeasure_apply
#print axioms cf31ActualOpenA8AbsoluteMeasure_univ
#print axioms cf31ActualOpenA8_integrable_iff_finiteAbsoluteMass
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
