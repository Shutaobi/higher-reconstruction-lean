import HigherReconstruction.DiagonalSection31CFOrderedA8Determinant31
import Mathlib.MeasureTheory.Integral.IntegrableOn

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

/-- The literal open domain in the published order of Euclidean
coordinates. It is the same configuration predicate, read via the
actual coordinate enumeration, not a different gauge. -/
def cf31OrderedOpenDomain (b n : ℕ) : Set (Fin (2*b+n) → ℝ) :=
  (cf31OrderedChartRead b n).symm ⁻¹' actualRealChartDomain31 b n

theorem cf31OrderedOpenDomain_measurable (b n : ℕ) :
    MeasurableSet (cf31OrderedOpenDomain b n) :=
  (cf31OrderedChartRead b n).symm.measurable (actualRealChartDomain_measurable31 b n)

theorem cf31OrderedOpenDomain_preimage (b n : ℕ) :
    cf31OrderedChartRead b n ⁻¹' cf31OrderedOpenDomain b n = actualRealChartDomain31 b n := by
  ext x
  change (cf31OrderedChartRead b n).symm (cf31OrderedChartRead b n x) ∈
    actualRealChartDomain31 b n ↔ x ∈ actualRealChartDomain31 b n
  rw [(cf31OrderedChartRead b n).symm_apply_apply]

theorem cf31OrderedOpenMeasure_preserving (b n : ℕ) :
    MeasurePreserving (cf31OrderedChartRead b n)
      ((actualRealSlotVolume31 b n).restrict (actualRealChartDomain31 b n))
      ((RealGround.groundProduct (2*b+n)).restrict (cf31OrderedOpenDomain b n)) := by
  have h := (cf31OrderedChartRead_preserving b n).restrict_preimage_emb
    (cf31OrderedChartRead b n).measurableEmbedding (cf31OrderedOpenDomain b n)
  rw [cf31OrderedOpenDomain_preimage] at h
  exact h

/-- This is the actual all-top L¹ *read* across the canonical change
of coordinates.  It neither asserts absolute convergence of the
compactified angles nor uses a second integrator or scalar. -/
theorem cf31OrderedA8_integrable_iff {b n : ℕ} (G : Graph b n) :
    IntegrableOn (fun y => (cf31OrderedA8Matrix G y).det)
      (cf31OrderedOpenDomain b n) (RealGround.groundProduct (2*b+n)) ↔
    Integrable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G)
      (actualRealChartVolume31 b n) := by
  have h := (cf31OrderedOpenMeasure_preserving b n).integrable_comp_emb
    (cf31OrderedChartRead b n).measurableEmbedding
    (g := fun y => (cf31OrderedA8Matrix G y).det)
  have e : (fun y => (cf31OrderedA8Matrix G y).det) ∘ (cf31OrderedChartRead b n) =
      cf31AmbientNormalizedA8 G := funext (cf31OrderedA8Matrix_det G)
  rw [e] at h
  exact h.symm.trans (cf31AmbientNormalizedA8_integrable_iff G)

theorem cf31OrderedA8_integral_eq_open {b n : ℕ} (G : Graph b n) :
    (∫ y in cf31OrderedOpenDomain b n, (cf31OrderedA8Matrix G y).det
      ∂(RealGround.groundProduct (2*b+n))) =
    ∫ x : OpenChart ℝ b n, printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x
      ∂(actualRealChartVolume31 b n) := by
  have h := (cf31OrderedOpenMeasure_preserving b n).integral_comp'
    (fun y => (cf31OrderedA8Matrix G y).det)
  simp only [cf31OrderedA8Matrix_det] at h
  have k := actualRealChartIntegral_eq_setIntegral31 b n (cf31AmbientNormalizedA8 G)
  change
    (∫ x : OpenChart ℝ b n, printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x
      ∂(actualRealChartVolume31 b n)) =
    ∫ x in actualRealChartDomain31 b n, cf31AmbientNormalizedA8 G x
      ∂(actualRealSlotVolume31 b n) at k
  exact h.symm.trans k.symm

#print axioms cf31OrderedOpenDomain_measurable
#print axioms cf31OrderedOpenMeasure_preserving
#print axioms cf31OrderedA8_integrable_iff
#print axioms cf31OrderedA8_integral_eq_open
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
