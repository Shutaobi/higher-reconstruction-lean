import HROriginalKMPublishedRawCompletedExtendedQuotient

/-! The genuine affine original completed graph chart is isomorphic to
the extended old quotient over the very same marked polynomial chart
and over the very same original old graph chart. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HROriginalPublishedRawFrameCompletedSpec HROriginalKMRawAllExactPullbacks
open HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
attribute [local instance] oldKernelAmbientRing oldKernelDenseRing oldKernelCutRing

def publishedRawCompletedExtendedQuotientSpecIso (a : OriginalPublishedFrameIndex) :
    publishedRawFrameCompleted K c i hi a ≅
      Spec (CommRingCat.of (PublishedRawCompletedExtendedQuotient K c i hi a)) :=
  exactSpecRingEquiv (publishedRawCompletedExtendedQuotientEquiv K c i hi a)

theorem publishedRawCompletedExtendedQuotientSpecIso_ambient
    (a : OriginalPublishedFrameIndex) :
    (publishedRawCompletedExtendedQuotientSpecIso K c i hi a).hom ≫
      exactSpecMap (Ideal.Quotient.mk (publishedRawCompletedExtendedIdeal K c i hi a)) =
      publishedRawCompletedChartIntoMarkedAffine K c i hi a := by
  let e := publishedRawCompletedExtendedQuotientEquiv K c i hi a
  have h : CommRingCat.ofHom (Ideal.Quotient.mk (publishedRawCompletedExtendedIdeal K c i hi a)) ≫
      e.toCommRingCatIso.hom = rawOriginalCompletedFiveReadCat K c i hi a :=
    CommRingCat.hom_ext (RingHom.ext (publishedRawCompletedExtendedQuotientEquiv_ambient K c i hi a))
  change Spec.map e.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (publishedRawCompletedExtendedIdeal K c i hi a))) =
        Spec.map (rawOriginalCompletedFiveReadCat K c i hi a)
  rw [← Spec.map_comp, h]

theorem publishedRawCompletedExtendedQuotientSpecIso_old
    (a : OriginalPublishedFrameIndex) :
    (publishedRawCompletedExtendedQuotientSpecIso K c i hi a).hom ≫
      exactSpecMap (publishedRawCompletedExtendedQuotientFromOld K c i hi a) =
      publishedRawFrameCompletedToOld K c i hi a := by
  let e := publishedRawCompletedExtendedQuotientEquiv K c i hi a
  have h : CommRingCat.ofHom (publishedRawCompletedExtendedQuotientFromOld K c i hi a) ≫
      e.toCommRingCatIso.hom = rawGraphOldToCompletedCat K c i hi a :=
    CommRingCat.hom_ext (RingHom.ext (publishedRawCompletedExtendedQuotientEquiv_old K c i hi a))
  change Spec.map e.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (publishedRawCompletedExtendedQuotientFromOld K c i hi a)) =
        Spec.map (rawGraphOldToCompletedCat K c i hi a)
  rw [← Spec.map_comp, h]

#print axioms publishedRawCompletedExtendedQuotientSpecIso_ambient
#print axioms publishedRawCompletedExtendedQuotientSpecIso_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
