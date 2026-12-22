import D5GeoKMOriginalNativeVVOverWire
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! Canonical identification of the *existing* ordered V/V pair
tensor with its independently constructed actual native localization.
Both parts of the real original contraction coefficient map are read. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

def originalNativeVVPairIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfacePair K (some r) (some s)) i.1 i.2) ≅
      CommRingCat.of (OriginalNativeVV c i r s) :=
  originalCompletedChartCanonicalIso c (originalSixSurfacePair K (some r) (some s)) i.1 i.2
    (originalNativeVVOld c i r s) (originalNativeVVBase c i r s) (originalNativeVV_isPushout c i r s)

theorem originalNativeVVPairIso_old :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalSixSurfacePair K (some r) (some s)) i.1 i.2) ≫
        (originalNativeVVPairIso c i r s).hom = CommRingCat.ofHom (originalNativeVVOld c i r s) :=
  originalCompletedChartCanonicalIso_old c (originalSixSurfacePair K (some r) (some s)) i.1 i.2
    (originalNativeVVOld c i r s) (originalNativeVVBase c i r s) (originalNativeVV_isPushout c i r s)

theorem originalNativeVVPairIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalSixSurfacePair K (some r) (some s)) i.1 i.2) ≫
        (originalNativeVVPairIso c i r s).hom = CommRingCat.ofHom (originalNativeVVBase c i r s) :=
  originalCompletedChartCanonicalIso_completed c (originalSixSurfacePair K (some r) (some s)) i.1 i.2
    (originalNativeVVOld c i r s) (originalNativeVVBase c i r s) (originalNativeVV_isPushout c i r s)

#print axioms originalNativeVVPairIso_old
#print axioms originalNativeVVPairIso_completed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
