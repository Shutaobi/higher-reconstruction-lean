import D5GeoKMOriginalPushoutDiagramIso
import D5GeoKMOriginalCompletedTensorTripleRingPushout
import D5GeoKMOriginalSixCompletedNativeTriplePushouts
import D5GeoKMOriginalSixCompletedNativePairFstNatural

/-! The original completed triple tensor and the actual native triple
are isomorphic on all 216 slots. Both original localization
projections, rather than only the completed base coefficients, are read. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalSixCompletedNativeRingRoster HROriginalKMSixOldTripleCocycle
open HROriginalKMSixCompletedTripleMaps
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.HROriginalPushoutDiagramIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (a b d : Option (Fin 5))

def originalSixCompletedNativeTripleIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixTripleSurface K a b d) i.1 i.2) ≅
      originalSixCompletedNativeTripleRing c i a b d :=
  originalPushoutDiagramIso (originalCompletedTripleTensorRing_isPushout c i a b d)
    (originalSixCompletedNativeTriple_isPushout c i a b d)
    (originalSixCompletedNativeRingIso c i a)
    (originalSixCompletedNativePairIso c i a b) (originalSixCompletedNativePairIso c i a d)
    (originalSixCompletedNativePairFst_natural c i a b).symm (originalSixCompletedNativePairFst_natural c i a d).symm

theorem originalSixCompletedNativeTripleIso_left :
    CommRingCat.ofHom (originalSixCompletedTripleTensorLeft K a b d c i.1 i.2) ≫
        (originalSixCompletedNativeTripleIso c i a b d).hom =
      (originalSixCompletedNativePairIso c i a b).hom ≫ originalSixCompletedNativeTripleLeft c i a b d :=
  originalPushoutDiagramIso_left (originalCompletedTripleTensorRing_isPushout c i a b d)
    (originalSixCompletedNativeTriple_isPushout c i a b d)
    (originalSixCompletedNativeRingIso c i a)
    (originalSixCompletedNativePairIso c i a b) (originalSixCompletedNativePairIso c i a d)
    (originalSixCompletedNativePairFst_natural c i a b).symm (originalSixCompletedNativePairFst_natural c i a d).symm

theorem originalSixCompletedNativeTripleIso_right :
    CommRingCat.ofHom (originalSixCompletedTripleTensorRight K a b d c i.1 i.2) ≫
        (originalSixCompletedNativeTripleIso c i a b d).hom =
      (originalSixCompletedNativePairIso c i a d).hom ≫ originalSixCompletedNativeTripleRight c i a b d :=
  originalPushoutDiagramIso_right (originalCompletedTripleTensorRing_isPushout c i a b d)
    (originalSixCompletedNativeTriple_isPushout c i a b d)
    (originalSixCompletedNativeRingIso c i a)
    (originalSixCompletedNativePairIso c i a b) (originalSixCompletedNativePairIso c i a d)
    (originalSixCompletedNativePairFst_natural c i a b).symm (originalSixCompletedNativePairFst_natural c i a d).symm

#print axioms originalSixCompletedNativeTripleIso_left
#print axioms originalSixCompletedNativeTripleIso_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
