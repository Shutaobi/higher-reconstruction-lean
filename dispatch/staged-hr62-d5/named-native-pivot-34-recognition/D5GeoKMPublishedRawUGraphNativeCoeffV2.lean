import HROriginalKMPublishedRawUProductClosedScalar
import D5GeoKMOriginalFirstUCompletedNativeWholePushout
import D5GeoKMOriginalChangeLeftPushout

/-! Independent native first-chart coefficient action into the same
published completed raw U graph. It is induced by the genuine old
small-product quotient on constants and the actual completed base,
before choosing the four polynomial coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawUProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
open HigherReconstruction.D5Contact.HROriginalChangeLeftPushout
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeCoeffRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeCoeffSmallAmbient : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeCoeffDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawUGraphNativeCoeffRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

def publishedRawUGraphNativeCoeffOld (f : Fin 4 → Bool) :
    OldUChart K →+* OriginalRawFrameClosureRing K false f :=
  (originalUFirstWireProduct_closedProjection K f).comp (MvPolynomial.C : OldUChart K →+* OriginalWholeUNormalizedAmbient K)

theorem publishedRawUGraphNativeCoeffOld_surface (f : Fin 4 → Bool) :
    CommRingCat.ofHom (originalOldUSurfaceArrow (K := K)) ≫ CommRingCat.ofHom (publishedRawUGraphNativeCoeffOld K f) =
      CommRingCat.ofHom (publishedRawFrameWireScalar K (false, f)) :=
  CommRingCat.hom_ext (publishedRawUProductProjection_readsWire K f)

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

def publishedRawUGraphNativeCoeff :
    CommRingCat.of (ActualUCompletedChart c i) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) :=
  changeOldPushout (originalOldUCompleted_isPushout c i) (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K (false, f)) i.1 i.2)
    (CommRingCat.ofHom (publishedRawUGraphNativeCoeffOld K f)) (publishedRawUGraphNativeCoeffOld_surface K f)

theorem publishedRawUGraphNativeCoeff_old :
    CommRingCat.ofHom (originalOldUCompletedRead c i) ≫ publishedRawUGraphNativeCoeff c i f =
      CommRingCat.ofHom (publishedRawUGraphNativeCoeffOld K f) ≫
        CommRingCat.ofHom (originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) :=
  changeOldPushout_old (originalOldUCompleted_isPushout c i) (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K (false, f)) i.1 i.2)
    (CommRingCat.ofHom (publishedRawUGraphNativeCoeffOld K f)) (publishedRawUGraphNativeCoeffOld_surface K f)

theorem publishedRawUGraphNativeCoeff_base :
    CommRingCat.ofHom (sideBase (actual c i).rev) ≫ publishedRawUGraphNativeCoeff c i f =
      CommRingCat.ofHom (completedTargetToSecondArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) :=
  changeOldPushout_base (originalOldUCompleted_isPushout c i) (originalChart_completed_overWire_isPushout c (publishedRawFrameWireScalar K (false, f)) i.1 i.2)
    (CommRingCat.ofHom (publishedRawUGraphNativeCoeffOld K f)) (publishedRawUGraphNativeCoeffOld_surface K f)

#print axioms publishedRawUGraphNativeCoeffOld_surface
#print axioms publishedRawUGraphNativeCoeff_old
#print axioms publishedRawUGraphNativeCoeff_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
