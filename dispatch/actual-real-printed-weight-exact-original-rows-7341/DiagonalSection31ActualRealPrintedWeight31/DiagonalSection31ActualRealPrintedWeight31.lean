import HigherReconstruction.DiagonalSection31ActualRealStarAnalytic31
import HigherReconstruction.HRMarkedCFPrintedWeight31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory

/-- The printed A.8 wedge in the literal ordered chart, with one
normalizing factor per slot and real coefficient map equal to the identity. -/
theorem actualRealAnalytic_printedWeight31 {b n : ℕ} (G : Graph b n) :
    (actualRealAnalytic31.volumes b n).weight G =
      (∫ x : OpenChart ℝ b n, printedCFDensity31 G x ∂(actualRealChartVolume31 b n)) /
        (2 * Real.pi) ^ Fintype.card (Slot b n) := by
  simpa only [actualRealAnalytic_chart31, actualRealAnalytic_tau31,
      actualRealAnalytic_scalar31, RingHom.id_apply] using
    (originalCFWeight_printed_chart31 actualRealAnalytic31 G)

#print axioms actualRealAnalytic_printedWeight31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
