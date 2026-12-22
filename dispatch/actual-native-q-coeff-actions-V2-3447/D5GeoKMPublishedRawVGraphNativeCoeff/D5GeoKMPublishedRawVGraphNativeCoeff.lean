import HROriginalKMPublishedRawVProductClosedScalar
import D5GeoKMOriginalFirstVCompletedW4Pushout
import D5GeoKMOriginalChangeLeftPushout

/-! Independent native first-chart coefficient action into the same
published completed raw V graph. It is induced by the genuine old
small-product quotient on constants and the actual completed base,
before choosing the four polynomial coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstVWireSide
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawVProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.HROriginalChangeLeftPushout
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeCoeffRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeCoeffSmallAmbient : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeCoeffDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawVGraphNativeCoeffRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

def publishedRawVGraphNativeCoeffOld (f : Fin 4 → Bool) :
    OldVChart K →+* OriginalRawFrameClosureRing K true f :=
  (originalVFirstWireProduct_closedProjection K f).comp (MvPolynomial.C : OldVChart K →+* ResidualAmbient K)

theorem publishedRawVGraphNativeCoeffOld_surface (f : Fin 4 → Bool) :
    CommRingCat.ofHom (originalOldVSurfaceArrow (K := K)) ≫ CommRingCat.ofHom (publishedRawVGraphNativeCoeffOld K f) =
      CommRingCat.ofHom (publishedRawFrameWireScalar K (true, f)) :=
  CommRingCat.hom_ext (publishedRawVProductProjection_readsWire K f)

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

def publishedRawVGraphNativeCoeff :
    CommRingCat.of (KMOverlap.VChart c i) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) :=
  changeOldPushout (originalOldV_w4Native_isPushout c i) (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K (true, f)) i.1 i.2)
    (CommRingCat.ofHom (publishedRawVGraphNativeCoeffOld K f)) (publishedRawVGraphNativeCoeffOld_surface K f)

theorem publishedRawVGraphNativeCoeff_old :
    CommRingCat.ofHom (w4OldNative c i) ≫ publishedRawVGraphNativeCoeff c i f =
      CommRingCat.ofHom (publishedRawVGraphNativeCoeffOld K f) ≫
        CommRingCat.ofHom (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) :=
  changeOldPushout_old (originalOldV_w4Native_isPushout c i) (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K (true, f)) i.1 i.2)
    (CommRingCat.ofHom (publishedRawVGraphNativeCoeffOld K f)) (publishedRawVGraphNativeCoeffOld_surface K f)

theorem publishedRawVGraphNativeCoeff_base :
    CommRingCat.ofHom (vChartScalar c i) ≫ publishedRawVGraphNativeCoeff c i f =
      CommRingCat.ofHom (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) :=
  changeOldPushout_base (originalOldV_w4Native_isPushout c i) (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K (true, f)) i.1 i.2)
    (CommRingCat.ofHom (publishedRawVGraphNativeCoeffOld K f)) (publishedRawVGraphNativeCoeffOld_surface K f)

#print axioms publishedRawVGraphNativeCoeffOld_surface
#print axioms publishedRawVGraphNativeCoeff_old
#print axioms publishedRawVGraphNativeCoeff_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
