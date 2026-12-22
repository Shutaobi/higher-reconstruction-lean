import D5GeoKMPublishedRawUNativeProjectionCompare
import D5GeoKMNamedPrincipalLocalizationPushout

/-! The exact smaller native chart embeds with the same ideal as the
already established original completed graph embedding. Its restriction
to any displayed ambient principal open is the actual ring pushout. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawUProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance nativeProjectionUClosedRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionUClosedSmallAmbient : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeProjectionUClosedDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawUGraphNativeProjectionClosedRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawUProductCompletedClosed

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.NamedPrincipalBaseChange

theorem publishedRawUNativeProjection_compare_read (x : secondCompletedArcTensor c (publishedRawUProductScalar K) i.1 i.2) :
    publishedRawUNativeProjection c i f ((publishedUCompletedAmbientIso c i).hom.hom x) =
      publishedRawUCompletedProjection K c i.1 i.2 f x :=
  congrArg (fun g : CommRingCat.of (secondCompletedArcTensor c (publishedRawUProductScalar K) i.1 i.2) ⟶ CommRingCat.of (secondCompletedArcTensor c (publishedRawFrameWireScalar K (false, f)) i.1 i.2) => g.hom x)
    (publishedRawUNativeProjection_compare c i f)

theorem publishedRawUNativeProjection_surjective :
    Function.Surjective (publishedRawUNativeProjection c i f) := by
  intro y
  obtain ⟨x, hx⟩ := publishedRawUCompletedProjection_surjective K c i.1 i.2 f y
  exact ⟨(publishedUCompletedAmbientIso c i).hom.hom x, (publishedRawUNativeProjection_compare_read c i f x).trans hx⟩

theorem publishedRawUNativeProjection_original_kernel :
    Ideal.comap (publishedUCompletedAmbientIso c i).hom.hom (RingHom.ker (publishedRawUNativeProjection c i f)) =
      RingHom.ker (publishedRawUCompletedProjection K c i.1 i.2 f) := by
  ext x
  change publishedRawUNativeProjection c i f ((publishedUCompletedAmbientIso c i).hom.hom x) = 0 ↔
    publishedRawUCompletedProjection K c i.1 i.2 f x = 0
  rw [publishedRawUNativeProjection_compare_read]

theorem publishedRawUNativeProjection_principal_isPushout (a : PublishedUCompletedAmbient c i) :
    IsPushout (principalBase a) (CommRingCat.ofHom (publishedRawUNativeProjection c i f))
      (CommRingCat.ofHom (localizeAlong (publishedRawUNativeProjection c i f) a))
      (principalTarget (publishedRawUNativeProjection c i f) a) :=
  principalLocalization_isPushout (publishedRawUNativeProjection c i f) a

#print axioms publishedRawUNativeProjection_surjective
#print axioms publishedRawUNativeProjection_original_kernel
#print axioms publishedRawUNativeProjection_principal_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
