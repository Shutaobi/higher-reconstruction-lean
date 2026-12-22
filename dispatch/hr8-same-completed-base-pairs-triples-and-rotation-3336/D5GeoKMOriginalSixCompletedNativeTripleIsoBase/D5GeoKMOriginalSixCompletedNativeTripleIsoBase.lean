import D5GeoKMOriginalSixCompletedNativeTripleTensorIso
import D5GeoKMOriginalSixCompletedNativePairIsoBase
import D5GeoKMOriginalSixCompletedNativeTripleBaseReads

/-! The 216 triple comparisons have the literal same completed
projection, after reading even the old arc-transition base factors. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalKMSixArcPairPrincipal HROriginalKMSixProductTriples HROriginalKMSixOldTripleCocycle
open HROriginalKMSixArcTripleMaps HROriginalKMSixCompletedTripleMaps HROriginalKMSixOldTripleRotate
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartFunctor
open HigherReconstruction.D5Contact.HROriginalBaseNaturality
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (a b d : Option (Fin 5))

private theorem originalSixCompletedTripleTensorLeft_base :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfacePair K a b) i.1 i.2) ≫
        CommRingCat.ofHom (originalSixCompletedTripleTensorLeft K a b d c i.1 i.2) =
      CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixTripleSurface K a b d) i.1 i.2) :=
  CommRingCat.hom_ext (RingHom.ext (originalChart_secondArcMap_reads_completed_target c
    (originalSixSurfacePair K a b) (originalSixTripleSurface K a b d) (originalSixTripleFstRing K a b d)
    (originalSixTripleFst_over K a b d) i.1 i.2))

theorem originalSixCompletedNativeTripleIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixTripleSurface K a b d) i.1 i.2) ≫
        (originalSixCompletedNativeTripleIso c i a b d).hom =
      originalSixCompletedNativeTripleBaseLeg c i a b d :=
  preserveBaseViaNaturality _ _ _ _ _ _ _ _
    (originalSixCompletedTripleTensorLeft_base c i a b d)
    (originalSixCompletedNativePairIso_completed c i a b)
    (originalSixCompletedNativeTripleLeft_base c i a b d)
    (originalSixCompletedNativeTripleIso_left c i a b d).symm

#print axioms originalSixCompletedNativeTripleIso_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
