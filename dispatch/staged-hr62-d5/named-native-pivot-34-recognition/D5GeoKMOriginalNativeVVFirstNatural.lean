import D5GeoKMOriginalNativeVVPairIso
import D5GeoKMOriginalFiveCompletedResidualNativeIso
import HROriginalKMSixCompletedPairPrincipal

/-! The existing original V/V pair's first projection is
the precise native-map projection under the canonical completed
comparisons. This transports the original chart map, not only scalar data. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HROriginalSecondChartOriginalSurface
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartCanonicalIso
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (r s : Fin 5)

open HROriginalKMSixCompletedPairPrincipal

local instance originalNativeVVFirstNaturalPivotRing : CommRing (NativePivotAt c i r) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i r)

theorem originalNativeVVFirst_natural :
    (originalFiveCompletedNativeIso c i r).hom ≫ CommRingCat.ofHom (originalNativeVVFirst c i r s) =
      CommRingCat.ofHom (originalSixCompletedPairFstMap K c (some r) (some s) i.1 i.2) ≫
        (originalNativeVVPairIso c i r s).hom :=
  originalCompletedChartCanonicalIso_natural c (originalPivotSurfaceScalar K r) i.1 i.2
    (residualNative c i r) (originalFiveCompletedBase c i r) (originalFiveCompleted_isPushout_overWire c i r)
    (originalSixSurfacePair K (some r) (some s)) (originalSixPairFstRing K (some r) (some s)).hom rfl
    (originalNativeVVOld c i r s) (originalNativeVVBase c i r s)
    (originalNativeVV_isPushout c i r s) (originalNativeVVFirst c i r s)
    (RingHom.ext (originalNativeVVFirst_old c i r s)) rfl

#print axioms originalNativeVVFirst_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
