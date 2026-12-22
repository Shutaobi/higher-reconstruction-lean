import D5GeoKMOriginalNativeVVPairIso
import D5GeoKMOriginalFiveCompletedResidualNativeIso
import D5GeoKMOriginalNativeVVSecondLeg
import HROriginalKMSixCompletedPairSwap

/-! The existing original V/V pair's second projection is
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

open HROriginalKMSixCompletedPairSwap

local instance originalNativeVVSecondNaturalPivotRing : CommRing (NativePivotAt c i s) :=
  Ideal.Quotient.commRing (nativePivotAtIdeal c i s)

theorem originalNativeVVSecond_natural :
    (originalFiveCompletedNativeIso c i s).hom ≫ CommRingCat.ofHom (originalNativeVVSecond c i r s) =
      CommRingCat.ofHom (originalSixCompletedPairSndMap K c (some r) (some s) i.1 i.2) ≫
        (originalNativeVVPairIso c i r s).hom :=
  originalCompletedChartCanonicalIso_natural c (originalPivotSurfaceScalar K s) i.1 i.2
    (residualNative c i s) (originalFiveCompletedBase c i s) (originalFiveCompleted_isPushout_overWire c i s)
    (originalSixSurfacePair K (some r) (some s)) (originalSixPairSndRing K (some r) (some s)).hom (originalSixSurfacePair_snd K (some r) (some s))
    (originalNativeVVOld c i r s) (originalNativeVVBase c i r s)
    (originalNativeVV_isPushout c i r s) (originalNativeVVSecond c i r s)
    (RingHom.ext (originalNativeVVSecond_old c i r s)) (originalNativeVVSecond_completed c i r s)

#print axioms originalNativeVVSecond_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
