import D5GeoKMPublishedRawVGraphNativeCoeff
import D5GeoKMPublishedVCompletedAmbientCoordinates
import D5GeoKMPublishedRawVCompletedProjectionSlots

/-! The actual smaller completed original V-ambient projection
expressed by its native coefficient action and each marked original
ratio, rather than defined by conjugating the old projection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstVWireSide
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawVProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeProjectionVRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionVSmallAmbient : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeProjectionVDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawVGraphNativeProjectionRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

def publishedRawVNativeProjectionRatio (j : Fin 4) : secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2 :=
  originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (true, f)) i.1 i.2
    (originalVFirstWireProduct_closedProjection K f (MvPolynomial.X j : ResidualAmbient K))

def publishedRawVNativeProjection : PublishedVCompletedAmbient c i →+* secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2 :=
  MvPolynomial.eval₂Hom (publishedRawVGraphNativeCoeff c i f).hom (publishedRawVNativeProjectionRatio c i f)

theorem publishedRawVNativeProjection_coeff (a : KMOverlap.VChart c i) :
    publishedRawVNativeProjection c i f (MvPolynomial.C a) = (publishedRawVGraphNativeCoeff c i f).hom a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem publishedRawVNativeProjection_slot (j : Fin 4) :
    publishedRawVNativeProjection c i f (MvPolynomial.X j) = publishedRawVNativeProjectionRatio c i f j :=
  MvPolynomial.eval₂Hom_X' _ _ _

#print axioms publishedRawVNativeProjection_coeff
#print axioms publishedRawVNativeProjection_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
