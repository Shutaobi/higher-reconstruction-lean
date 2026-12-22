import D5GeoKMPublishedRawUGraphNativeCoeff
import D5GeoKMPublishedUCompletedAmbientCoordinates
import D5GeoKMPublishedRawUCompletedProjectionSlots

/-! The actual smaller completed original U-ambient projection
expressed by its native coefficient action and each marked original
ratio, rather than defined by conjugating the old projection. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawUProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

def publishedRawUNativeProjectionRatio (j : Fin 4) : secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2 :=
  originalChartReadIntoCompletion c (publishedRawFrameWireScalar K (false, f)) i.1 i.2
    (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j : FirstOriginalReciprocalRawFour K))

def publishedRawUNativeProjection : PublishedUCompletedAmbient c i →+* secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2 :=
  MvPolynomial.eval₂Hom (publishedRawUGraphNativeCoeff c i f).hom (publishedRawUNativeProjectionRatio c i f)

theorem publishedRawUNativeProjection_coeff (a : ActualUCompletedChart c i) :
    publishedRawUNativeProjection c i f (MvPolynomial.C a) = (publishedRawUGraphNativeCoeff c i f).hom a :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem publishedRawUNativeProjection_slot (j : Fin 4) :
    publishedRawUNativeProjection c i f (MvPolynomial.X j) = publishedRawUNativeProjectionRatio c i f j :=
  MvPolynomial.eval₂Hom_X' _ _ _

#print axioms publishedRawUNativeProjection_coeff
#print axioms publishedRawUNativeProjection_slot
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
