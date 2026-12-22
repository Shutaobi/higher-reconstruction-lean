import D5GeoKMOriginalNativeMixedOldSixthWireLeg
import HROriginalKMSixArcPairPrincipal
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! Identify both literal mixed pair tensors of the original six-atlas
with the same native completed common ring. The lower scalar is read
on the actual original sixth projection in either pair ordering. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

theorem originalMixedNoneSome_surface :
    originalSixSurfacePair K none (some r) = originalMixedOldCommonSurfaceArrow (K := K) :=
  originalMixedOldSixthArrow_surface K

theorem originalMixedSomeNone_surface :
    originalSixSurfacePair K (some r) none = originalMixedOldCommonSurfaceArrow (K := K) :=
  (originalSixSurfacePair_snd K (some r) none).symm.trans (originalMixedOldSixthArrow_surface K)

theorem originalMixedNoneSome_completed_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K none (some r)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalMixedNativeCommonRead c i))
      (CommRingCat.ofHom (originalMixedNativeCompletedBase c i)) := by
  rw [originalMixedNoneSome_surface]
  exact originalMixedNativeCommon_isPushout c i

theorem originalMixedSomeNone_completed_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K (some r) none))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalMixedNativeCommonRead c i))
      (CommRingCat.ofHom (originalMixedNativeCompletedBase c i)) := by
  rw [originalMixedSomeNone_surface]
  exact originalMixedNativeCommon_isPushout c i

def originalMixedNoneSomeNativeIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfacePair K none (some r)) i.1 i.2) ≅
      CommRingCat.of (ActualCompletedVNativeMixed c i) :=
  originalCompletedChartCanonicalIso c (originalSixSurfacePair K none (some r)) i.1 i.2
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedNoneSome_completed_isPushout c i r)

def originalMixedSomeNoneNativeIso :
    CommRingCat.of (secondCompletedArcTensor c (originalSixSurfacePair K (some r) none) i.1 i.2) ≅
      CommRingCat.of (ActualCompletedVNativeMixed c i) :=
  originalCompletedChartCanonicalIso c (originalSixSurfacePair K (some r) none) i.1 i.2
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedSomeNone_completed_isPushout c i r)

theorem originalMixedNoneSomeNativeIso_old :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalSixSurfacePair K none (some r)) i.1 i.2) ≫
        (originalMixedNoneSomeNativeIso c i r).hom =
      CommRingCat.ofHom (originalMixedNativeCommonRead c i) :=
  originalCompletedChartCanonicalIso_old c (originalSixSurfacePair K none (some r)) i.1 i.2
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedNoneSome_completed_isPushout c i r)

theorem originalMixedSomeNoneNativeIso_old :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalSixSurfacePair K (some r) none) i.1 i.2) ≫
        (originalMixedSomeNoneNativeIso c i r).hom =
      CommRingCat.ofHom (originalMixedNativeCommonRead c i) :=
  originalCompletedChartCanonicalIso_old c (originalSixSurfacePair K (some r) none) i.1 i.2
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedSomeNone_completed_isPushout c i r)

#print axioms originalMixedNoneSome_completed_isPushout
#print axioms originalMixedSomeNone_completed_isPushout
#print axioms originalMixedNoneSomeNativeIso_old
#print axioms originalMixedSomeNoneNativeIso_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
