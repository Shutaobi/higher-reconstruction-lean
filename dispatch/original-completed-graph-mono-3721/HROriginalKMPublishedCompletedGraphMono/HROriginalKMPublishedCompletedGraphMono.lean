import HROriginalKMPublishedCompletedGraphClosed
import HROriginalKMMonoOverTargetCover
import HROriginalKMSpecSurjectionMono

/-! Schematic uniqueness for the exact original closed graph, not just point
injectivity. Use the actual 32 pullbacks of the completed ambient cover. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalRawFiveGenerators HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalKMMonoOverTargetCover HROriginalKMSpecSurjectionMono
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompletedIntoAmbient_mono : Mono (publishedCompletedIntoAmbient K c i hi) := by
  apply mono_of_pullback_openCover (completedOriginalAmbientCover K c i hi)
    (publishedCompletedIntoAmbient K c i hi)
    (publishedRawFrameCompleted K c i hi) (publishedRawFrameCompletedIncl K c i hi)
    (publishedRawCompletedChartIntoMarkedAffine K c i hi)
    (publishedCompletedChart_over_completed_ambient K c i hi)
  intro a
  change Mono (Spec.map (rawOriginalCompletedFiveReadCat K c i hi a))
  exact nativeSpec_surjection_mono (rawOriginalCompletedFiveReadCat K c i hi a)
    (rawOriginalCompletedFiveRead_surj K c i hi a)

#print axioms publishedCompletedIntoAmbient_mono
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
