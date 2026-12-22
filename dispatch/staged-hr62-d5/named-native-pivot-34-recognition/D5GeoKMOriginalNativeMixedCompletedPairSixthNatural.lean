import D5GeoKMOriginalNativeMixedCompletedPairIso
import HROriginalKMSixCompletedPairSwap
import D5GeoKMOriginalNativeMixedCompletedSixthLeg

/-! Both actual ordered mixed restrictions from the sixth native chart. The pair
ring and both base maps are the independently read old and completed
maps; no localization is added to a whole chart. -/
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

open HROriginalKMSixCompletedPairPrincipal HROriginalKMSixCompletedPairSwap
variable (r : Fin 5)

theorem originalMixedNoneSome_sixth_natural :
    (originalSixthCompletedNativeIso c i).hom ≫ CommRingCat.ofHom (originalMixedNativeFromSixth c i) =
      CommRingCat.ofHom (originalSixCompletedPairFstMap K c none (some r) i.1 i.2) ≫
        (originalMixedNoneSomeNativeIso c i r).hom :=
  originalCompletedChartCanonicalIso_natural c (originalSixthSurfaceScalar K) i.1 i.2
    (originalSixthCompletedNativeRead c i) (originalSixthCompletedBase c i) (originalSixthCompleted_isPushout_overWire c i)
    (originalSixSurfacePair K none (some r)) (originalSixPairFstRing K none (some r)).hom rfl
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedNoneSome_completed_isPushout c i r) (originalMixedNativeFromSixth c i)
    (originalMixedNativeFromSixth_old c i) (originalMixedNativeFromSixth_completed c i)

theorem originalMixedSomeNone_sixth_natural :
    (originalSixthCompletedNativeIso c i).hom ≫ CommRingCat.ofHom (originalMixedNativeFromSixth c i) =
      CommRingCat.ofHom (originalSixCompletedPairSndMap K c (some r) none i.1 i.2) ≫
        (originalMixedSomeNoneNativeIso c i r).hom :=
  originalCompletedChartCanonicalIso_natural c (originalSixthSurfaceScalar K) i.1 i.2
    (originalSixthCompletedNativeRead c i) (originalSixthCompletedBase c i) (originalSixthCompleted_isPushout_overWire c i)
    (originalSixSurfacePair K (some r) none) (originalSixPairSndRing K (some r) none).hom (originalSixSurfacePair_snd K (some r) none)
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedSomeNone_completed_isPushout c i r) (originalMixedNativeFromSixth c i)
    (originalMixedNativeFromSixth_old c i) (originalMixedNativeFromSixth_completed c i)

#print axioms originalMixedNoneSome_sixth_natural
#print axioms originalMixedSomeNone_sixth_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
