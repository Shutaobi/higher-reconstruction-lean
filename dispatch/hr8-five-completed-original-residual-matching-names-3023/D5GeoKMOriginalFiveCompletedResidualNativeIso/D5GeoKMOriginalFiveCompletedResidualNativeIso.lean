import D5GeoKMOriginalFiveCompletedResidualPushout
import HROriginalKMOriginalCompletedChartCanonicalIso

/-! The true two-step arc/complete tensor of every original residual
chart is its existing native pivot. The two maps into the actual
pushout are read, including the original p/q on every pivot. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r : Fin 5)

local instance originalCompletedFiveIsoPivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

abbrev OriginalFiveSecondCompletedRing :=
  secondCompletedArcTensor c (originalPivotSurfaceScalar K r) i.1 i.2

def originalFiveCompletedNativeIso :
    CommRingCat.of (OriginalFiveSecondCompletedRing c i r) ≅ CommRingCat.of (NativePivotAt c i r) :=
  originalCompletedChartCanonicalIso c (originalPivotSurfaceScalar K r) i.1 i.2 (residualNative c i r)
    (originalFiveCompletedBase c i r) (originalFiveCompleted_isPushout_overWire c i r)

theorem originalFiveCompletedNativeIso_old :
    CommRingCat.ofHom (originalChartReadIntoCompletion c (originalPivotSurfaceScalar K r) i.1 i.2) ≫
      (originalFiveCompletedNativeIso c i r).hom = CommRingCat.ofHom (residualNative c i r) :=
  originalCompletedChartCanonicalIso_old c (originalPivotSurfaceScalar K r) i.1 i.2
    (residualNative c i r) (originalFiveCompletedBase c i r) (originalFiveCompleted_isPushout_overWire c i r)

theorem originalFiveCompletedNativeIso_completed :
    CommRingCat.ofHom (completedTargetToSecondArcTensor c (originalPivotSurfaceScalar K r) i.1 i.2) ≫
      (originalFiveCompletedNativeIso c i r).hom = CommRingCat.ofHom (originalFiveCompletedBase c i r) :=
  originalCompletedChartCanonicalIso_completed c (originalPivotSurfaceScalar K r) i.1 i.2
    (residualNative c i r) (originalFiveCompletedBase c i r) (originalFiveCompleted_isPushout_overWire c i r)

private theorem originalFiveCompletedNativeIso_read (a : EAt K r) :
    (originalFiveCompletedNativeIso c i r).hom.hom
      (originalChartReadIntoCompletion c (originalPivotSurfaceScalar K r) i.1 i.2 a) =
        residualNative c i r a :=
  congrArg (fun h : CommRingCat.of (EAt K r) ⟶ CommRingCat.of (NativePivotAt c i r) => h.hom a)
    (originalFiveCompletedNativeIso_old c i r)

theorem originalFiveCompletedNativeIso_marked_p :
    (originalFiveCompletedNativeIso c i r).hom.hom
      (originalChartReadIntoCompletion c (originalPivotSurfaceScalar K r) i.1 i.2 (pAt K r)) =
        nativeAtP c i r :=
  (originalFiveCompletedNativeIso_read c i r (pAt K r)).trans (residualNative_P c i r)

theorem originalFiveCompletedNativeIso_marked_q :
    (originalFiveCompletedNativeIso c i r).hom.hom
      (originalChartReadIntoCompletion c (originalPivotSurfaceScalar K r) i.1 i.2 (qAt K r)) =
        nativeAtQ c i r :=
  (originalFiveCompletedNativeIso_read c i r (qAt K r)).trans (residualNative_Q c i r)

#print axioms originalFiveCompletedNativeIso_old
#print axioms originalFiveCompletedNativeIso_completed
#print axioms originalFiveCompletedNativeIso_marked_p
#print axioms originalFiveCompletedNativeIso_marked_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
