import D5GeoKMPublishedRawUNativeProjectionAtoms

/-! Equality of the two genuine completed graph projections, by
joint generation from the original polynomial ambient and the
completed base.  This is the exact same closed ray in the original
product, not only a closed immersion with the same image. -/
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

local instance nativeProjectionUCompareRawPolynomial : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance nativeProjectionUCompareSmallAmbient : CommRing (OriginalWholeUNormalizedAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := OldUChart K)
local instance nativeProjectionUCompareDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance publishedRawUGraphNativeProjectionCompareRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

variable {K} (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawUProductCompletedClosed

theorem publishedRawUNativeProjection_compare :
    (publishedUCompletedAmbientIso c i).hom ≫ CommRingCat.ofHom (publishedRawUNativeProjection c i f) =
      CommRingCat.ofHom (publishedRawUCompletedProjection K c i.1 i.2 f) := by
  apply (originalChart_completed_overWire_isPushout c (publishedRawUProductScalar K) i.1 i.2).hom_ext
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      exact publishedRawUNativeProjection_compare_C c i f a
    · intro j
      exact publishedRawUNativeProjection_compare_X c i f j
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact publishedRawUNativeProjection_compare_base c i f a

#print axioms publishedRawUNativeProjection_compare
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
