import D5GeoKMPublishedRawVNativeProjectionCompare
import D5GeoKMNamedPrincipalLocalizationPushout

/-! The exact smaller native chart embeds with the same ideal as the
already established original completed graph embedding. Its restriction
to any displayed ambient principal open is the actual ring pushout. -/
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

local instance nativeProjectionVClosedRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionVClosedSmallAmbient : CommRing (ResidualAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldVChart K)
local instance nativeProjectionVClosedDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawVGraphNativeProjectionClosedRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawVProductCompletedClosed

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange

theorem publishedRawVNativeProjection_compare_read (x : secondCompletedArcTensor c (publishedRawVProductScalar K) i.1 i.2) :
    publishedRawVNativeProjection c i f ((publishedVCompletedAmbientIso c i).hom.hom x) =
      publishedRawVCompletedProjection K c i.1 i.2 f x :=
  congrArg (fun g : CommRingCat.of (secondCompletedArcTensor c (publishedRawVProductScalar K) i.1 i.2) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (true, f)) i.1 i.2) => g.hom x)
    (publishedRawVNativeProjection_compare c i f)

theorem publishedRawVNativeProjection_surjective :
    Function.Surjective (publishedRawVNativeProjection c i f) := by
  intro y
  obtain ⟨x, hx⟩ := publishedRawVCompletedProjection_surjective K c i.1 i.2 f y
  exact ⟨(publishedVCompletedAmbientIso c i).hom.hom x, (publishedRawVNativeProjection_compare_read c i f x).trans hx⟩

theorem publishedRawVNativeProjection_original_kernel :
    Ideal.comap (publishedVCompletedAmbientIso c i).hom.hom (RingHom.ker (publishedRawVNativeProjection c i f)) =
      RingHom.ker (publishedRawVCompletedProjection K c i.1 i.2 f) := by
  ext x
  change publishedRawVNativeProjection c i f ((publishedVCompletedAmbientIso c i).hom.hom x) = 0 ↔
    publishedRawVCompletedProjection K c i.1 i.2 f x = 0
  rw [publishedRawVNativeProjection_compare_read]

theorem publishedRawVNativeProjection_principal_isPushout (a : PublishedVCompletedAmbient c i) :
    IsPushout (principalBase a) (CommRingCat.ofHom (publishedRawVNativeProjection c i f))
      (CommRingCat.ofHom (localizeAlong (publishedRawVNativeProjection c i f) a))
      (principalTarget (publishedRawVNativeProjection c i f) a) :=
  principalLocalization_isPushout (publishedRawVNativeProjection c i f) a

#print axioms publishedRawVNativeProjection_surjective
#print axioms publishedRawVNativeProjection_original_kernel
#print axioms publishedRawVNativeProjection_principal_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
