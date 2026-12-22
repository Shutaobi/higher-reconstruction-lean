import D5GeoKMOriginalNativeMixedCompletedSixthProjection
import D5GeoKMOriginalSixthCompletedNativeIso

/-! The native sixth-to-mixed restriction over the original completed
contraction target. Its old and completed coefficients are read
independently, without localizing the entire sixth chart at V. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual HROriginalFirstVWireSide
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

def originalMixedNativeFromSixth : ActualSixthCompletedNativeRing c i →+* ActualCompletedVNativeMixed c i :=
  (actualCompletedNativeMixedReciprocal c i).symm.toRingHom.comp (actualSixthNativeMixedProjection c i)

theorem originalMixedNativeFromSixth_old :
    (originalMixedNativeFromSixth c i).comp (originalSixthCompletedNativeRead c i) =
      (originalMixedNativeCommonRead c i).comp (originalMixedOldSixthArrow K) :=
  (originalMixedSixthCompleted_projection_comparison c i).symm

theorem originalMixedNativeFromSixth_completed :
    (originalMixedNativeFromSixth c i).comp (originalSixthCompletedBase c i) =
      originalMixedNativeCompletedBase c i := by
  apply RingHom.ext
  intro a
  change (actualCompletedNativeMixedReciprocal c i).symm
    (actualSixthNativeMixedProjection c i (originalSixthCompletedBase c i a)) =
      actualVNativeMixedProjection c i
        (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (vChartScalar c i a))
  rw [← actualCompletedMixedProjection_sameBase c i a, RingEquiv.symm_apply_apply]

#print axioms originalMixedNativeFromSixth_old
#print axioms originalMixedNativeFromSixth_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
