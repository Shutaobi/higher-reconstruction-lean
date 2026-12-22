import D5GeoKMOriginalNativeVVToMixed
import D5GeoKMOriginalNativeVVSwapLegs

/-! The actual V/V-to-sixth mixed restriction preserves both native
V projections. These equalities use actual old ratio maps and all
completed base coefficients, not only the dense normalized source. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalSecondChartOriginalSurface
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasPairs
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

private theorem originalMixedNativePivotRead_old_cat (t : Fin 5) :
    CommRingCat.ofHom (residualNative c i t) ≫ CommRingCat.ofHom (actualMixedNativePivotRead c i t) =
      CommRingCat.ofHom (originalMixedPivotOldRead K t) ≫ CommRingCat.ofHom (originalMixedNativeCommonRead c i) :=
  CommRingCat.hom_ext (RingHom.ext (actualMixedNativePivotRead_old c i t))

theorem originalNativeVVToMixed_first :
    CommRingCat.ofHom (originalNativeVVFirst c i r s) ≫ originalNativeVVToMixed c i r s =
      CommRingCat.ofHom (actualMixedNativePivotRead c i r) := by
  apply (originalFiveCompleted_isPushout_overWire c i r).hom_ext
  · have h : originalSixPairFstRing K (some r) (some s) ≫ CommRingCat.ofHom (originalVVToOldMixed K r s) =
        CommRingCat.ofHom (originalMixedPivotOldRead K r) :=
      CommRingCat.hom_ext (RingHom.ext (originalVVToOldMixed_first K r s))
    rw [← Category.assoc, originalNativeVVFirst_old_cat, Category.assoc,
      originalNativeVVToMixed_old, ← Category.assoc, h, originalMixedNativePivotRead_old_cat]
  · change CommRingCat.ofHom (originalFiveCompletedBase c i r) ≫
          (CommRingCat.ofHom (originalNativeVVFirst c i r s) ≫ originalNativeVVToMixed c i r s) =
        CommRingCat.ofHom ((actualMixedNativePivotRead c i r).comp (originalFiveCompletedBase c i r))
    rw [← Category.assoc]
    change CommRingCat.ofHom (originalNativeVVBase c i r s) ≫ originalNativeVVToMixed c i r s = _
    rw [originalNativeVVToMixed_completed, actualMixedNativePivotRead_completed]

theorem originalNativeVVToMixed_second :
    CommRingCat.ofHom (originalNativeVVSecond c i r s) ≫ originalNativeVVToMixed c i r s =
      CommRingCat.ofHom (actualMixedNativePivotRead c i s) := by
  apply (originalFiveCompleted_isPushout_overWire c i s).hom_ext
  · have h : originalSixPairSndRing K (some r) (some s) ≫ CommRingCat.ofHom (originalVVToOldMixed K r s) =
        CommRingCat.ofHom (originalMixedPivotOldRead K s) :=
      CommRingCat.hom_ext (RingHom.ext (originalVVToOldMixed_second K r s))
    rw [← Category.assoc, originalNativeVVSecond_old_cat, Category.assoc,
      originalNativeVVToMixed_old, ← Category.assoc, h, originalMixedNativePivotRead_old_cat]
  · change CommRingCat.ofHom (originalFiveCompletedBase c i s) ≫
          (CommRingCat.ofHom (originalNativeVVSecond c i r s) ≫ originalNativeVVToMixed c i r s) =
        CommRingCat.ofHom ((actualMixedNativePivotRead c i s).comp (originalFiveCompletedBase c i s))
    rw [← Category.assoc]
    change CommRingCat.ofHom ((originalNativeVVSecond c i r s).comp (originalFiveCompletedBase c i s)) ≫
      originalNativeVVToMixed c i r s = _
    rw [originalNativeVVSecond_completed, originalNativeVVToMixed_completed, actualMixedNativePivotRead_completed]

#print axioms originalNativeVVToMixed_first
#print axioms originalNativeVVToMixed_second
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
