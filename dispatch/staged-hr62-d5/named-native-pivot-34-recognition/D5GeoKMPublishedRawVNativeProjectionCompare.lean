import D5GeoKMPublishedRawVNativeProjectionAtoms

/-! Equality of the two genuine completed graph projections, by
joint generation from the original polynomial ambient and the
completed base.  This is the exact same closed ray in the original
product, not only a closed immersion with the same image. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open W4Universal UniversalResidual W4NativeSpecialization HROriginalFirstUWireSide HROriginalFirstVWireSide WireSideBaseChange
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawVProductClosedScalar
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (f : Fin 4 → Bool)

open HROriginalPublishedRawVProductCompletedClosed

theorem publishedRawVNativeProjection_compare :
    (publishedVCompletedAmbientIso c i).hom ≫ CommRingCat.ofHom (publishedRawVNativeProjection c i f) =
      CommRingCat.ofHom (publishedRawVCompletedProjection K c i.1 i.2 f) := by
  apply (originalChart_completed_overWire_isPushout c (publishedRawVProductScalar K) i.1 i.2).hom_ext
  · apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      exact publishedRawVNativeProjection_compare_C c i f a
    · intro j
      exact publishedRawVNativeProjection_compare_X c i f j
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact publishedRawVNativeProjection_compare_base c i f a

#print axioms publishedRawVNativeProjection_compare
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbientCoordinates
