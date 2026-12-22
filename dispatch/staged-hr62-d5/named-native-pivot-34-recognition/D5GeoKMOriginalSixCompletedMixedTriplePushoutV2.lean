import D5GeoKMOriginalSixCompletedNativePairEpi
import D5GeoKMOriginalNativeVVToMixedLegs

/-! True mixed native triple as the common refinement of the V/V
pair and the sixth/pivot pair.  The whole sixth is unchanged; the
further localization is imposed only on the actual common intersection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalFirstVWireSide HROriginalSixCompletedNativeRingRoster
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

open HigherReconstruction.D5Contact.HROriginalPrincipalPairEpi
variable (r s : Fin 5)

theorem originalNativeMixedTriple_center_pivot_isPushout :
    IsPushout (originalSixCompletedNativePairFst c i (some r) (some s))
      (originalSixCompletedNativePairFst c i (some r) none)
      (originalNativeVVToMixed c i r s) (𝟙 (CommRingCat.of (ActualCompletedVNativeMixed c i))) := by
  letI := originalSixCompletedNativePairFst_epi c i (some r) (some s)
  exact pushoutOfEpiFactor _ _ _ (originalNativeVVToMixed_first c i r s)

theorem originalNativeMixedTriple_center_sixth_isPushout :
    IsPushout (originalSixCompletedNativePairFst c i none (some r))
      (originalSixCompletedNativePairFst c i none (some s))
      (𝟙 (CommRingCat.of (ActualCompletedVNativeMixed c i)))
      (𝟙 (CommRingCat.of (ActualCompletedVNativeMixed c i))) := by
  letI := originalSixCompletedNativePairFst_epi c i none (some r)
  exact pushoutOfEpiFactor _ _ _ (Category.comp_id _)

theorem originalNativeMixedTriple_two_sixth_isPushout :
    IsPushout (originalSixCompletedNativePairFst c i (some r) none)
      (originalSixCompletedNativePairFst c i (some r) none)
      (𝟙 (CommRingCat.of (ActualCompletedVNativeMixed c i)))
      (𝟙 (CommRingCat.of (ActualCompletedVNativeMixed c i))) := by
  letI := originalSixCompletedNativePairFst_epi c i (some r) none
  exact pushoutOfEpiFactor _ _ _ (Category.comp_id _)

#print axioms originalNativeMixedTriple_center_pivot_isPushout
#print axioms originalNativeMixedTriple_center_sixth_isPushout
#print axioms originalNativeMixedTriple_two_sixth_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
