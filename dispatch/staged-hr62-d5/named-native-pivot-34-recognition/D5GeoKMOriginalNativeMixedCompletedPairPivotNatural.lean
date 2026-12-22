import D5GeoKMOriginalNativeMixedCompletedPairIso
import HROriginalKMSixCompletedPairSwap
import D5GeoKMOriginalNativeMixedCompletedVProjection
import D5GeoKMOriginalFiveCompletedResidualNativeIso

/-! Both actual ordered mixed restrictions from each residual native pivot. The pair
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

local instance originalMixedPairNaturalPivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

theorem originalMixedNoneSome_pivot_natural :
    (originalFiveCompletedNativeIso c i r).hom ≫ CommRingCat.ofHom (actualMixedNativePivotRead c i r) =
      CommRingCat.ofHom (originalSixCompletedPairSndMap K c none (some r) i.1 i.2) ≫
        (originalMixedNoneSomeNativeIso c i r).hom :=
  originalCompletedChartCanonicalIso_natural c (originalPivotSurfaceScalar K r) i.1 i.2
    (residualNative c i r) (originalFiveCompletedBase c i r) (originalFiveCompleted_isPushout_overWire c i r)
    (originalSixSurfacePair K none (some r)) (originalSixPairSndRing K none (some r)).hom (originalSixSurfacePair_snd K none (some r))
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedNoneSome_completed_isPushout c i r) (actualMixedNativePivotRead c i r)
    (RingHom.ext (actualMixedNativePivotRead_old c i r)) (actualMixedNativePivotRead_completed c i r)

theorem originalMixedSomeNone_pivot_natural :
    (originalFiveCompletedNativeIso c i r).hom ≫ CommRingCat.ofHom (actualMixedNativePivotRead c i r) =
      CommRingCat.ofHom (originalSixCompletedPairFstMap K c (some r) none i.1 i.2) ≫
        (originalMixedSomeNoneNativeIso c i r).hom :=
  originalCompletedChartCanonicalIso_natural c (originalPivotSurfaceScalar K r) i.1 i.2
    (residualNative c i r) (originalFiveCompletedBase c i r) (originalFiveCompleted_isPushout_overWire c i r)
    (originalSixSurfacePair K (some r) none) (originalSixPairFstRing K (some r) none).hom rfl
    (originalMixedNativeCommonRead c i) (originalMixedNativeCompletedBase c i)
    (originalMixedSomeNone_completed_isPushout c i r) (actualMixedNativePivotRead c i r)
    (RingHom.ext (actualMixedNativePivotRead_old c i r)) (actualMixedNativePivotRead_completed c i r)

#print axioms originalMixedNoneSome_pivot_natural
#print axioms originalMixedSomeNone_pivot_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
