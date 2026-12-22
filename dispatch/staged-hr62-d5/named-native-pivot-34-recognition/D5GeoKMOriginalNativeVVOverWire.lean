import D5GeoKMOriginalNativeResidualPrincipal
import D5GeoKMOriginalFiveCompletedResidualPushout
import HROriginalKMSixArcPairPrincipal

/-! The original ordered V/V overlap after actual completion is the
indicated native principal localization at the original slotBand.
Both base legs of the actual over-Wire pushout are explicit. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open OriginalRatioAmbient.HROriginalSecondPivotBands
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

local instance originalNativeVVPivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

abbrev OriginalNativeVV := OriginalNativeResidualPrincipal c i r (slotBand r s)

def originalNativeVVFirst : NativePivotAt c i r →+* OriginalNativeVV c i r s :=
  originalNativeResidualPrincipalRead c i r (slotBand r s)

def originalNativeVVOld : originalSixPairRing K (some r) (some s) →+* OriginalNativeVV c i r s :=
  originalNativeResidualPrincipalOld c i r (slotBand r s)

def originalNativeVVBase : Local.BaseRing c →+* OriginalNativeVV c i r s :=
  (originalNativeVVFirst c i r s).comp (originalFiveCompletedBase c i r)

theorem originalNativeVV_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixSurfacePair K (some r) (some s)))
      (CommRingCat.ofHom (wireToActualCompletedTarget c i.1 i.2))
      (CommRingCat.ofHom (originalNativeVVOld c i r s))
      (CommRingCat.ofHom (originalNativeVVBase c i r s)) :=
  (originalFiveCompleted_isPushout_overWire c i r).paste_horiz
    (originalNativeResidualPrincipal_isPushout c i r (slotBand r s))

omit [CharZero K] in
theorem originalNativeVVFirst_old (x : EAt K r) :
    originalNativeVVFirst c i r s (residualNative c i r x) =
      originalNativeVVOld c i r s ((originalSixPairFstRing K (some r) (some s)).hom x) :=
  (originalNativeResidualPrincipalOld_read c i r (slotBand r s) x).symm

#print axioms originalNativeVV_isPushout
#print axioms originalNativeVVFirst_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
