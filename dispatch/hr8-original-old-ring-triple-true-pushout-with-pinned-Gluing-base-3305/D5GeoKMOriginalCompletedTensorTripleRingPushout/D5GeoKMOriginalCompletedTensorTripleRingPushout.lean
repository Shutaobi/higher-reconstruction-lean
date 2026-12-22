import D5GeoKMOriginalNamedProductRingPushout
import HROriginalKMSixCompletedTripleNativeTensor

/-! The original completed tensor triple is itself a ring pushout.
The transport uses its checked equivalence from the same named
product principal localization and reads both actual legs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
open CategoryTheory CategoryTheory.Limits
open HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedPairPrincipal
open HROriginalKMSixCompletedProductTriples HROriginalKMSixCompletedTripleMaps
open HROriginalKMSixCompletedTripleTensor HROriginalKMSixCompletedTripleNativeTensor
open HigherReconstruction.D5Contact.HROriginalPrincipalUnionPushout
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (a b d : Option (Fin 5))

theorem originalCompletedTripleProductRing_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a b i.1 i.2))
      (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a d i.1 i.2))
      (CommRingCat.ofHom (originalSixCompletedTripleFstRing K a b d c i.1 i.2))
      (CommRingCat.ofHom (originalSixCompletedTripleSndRing K a b d c i.1 i.2)) :=
  namedProductRing_isPushout (originalSixCompletedPairFstDen K c a b i.1 i.2) (originalSixCompletedPairFstDen K c a d i.1 i.2)
    (originalSixCompletedPairFstMap K c a b i.1 i.2) (originalSixCompletedPairFstMap K c a d i.1 i.2)
    (originalSixCompletedPairFstPrincipalEquiv K c a b i.1 i.2) (originalSixCompletedPairFstPrincipalEquiv K c a d i.1 i.2)
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a b i.1 i.2))
    (RingHom.ext (originalSixCompletedPairFstPrincipalEquiv_reads K c a d i.1 i.2))

theorem originalCompletedTripleTensorRing_isPushout :
    IsPushout (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a b i.1 i.2))
      (CommRingCat.ofHom (originalSixCompletedPairFstMap K c a d i.1 i.2))
      (CommRingCat.ofHom (originalSixCompletedTripleTensorLeft K a b d c i.1 i.2))
      (CommRingCat.ofHom (originalSixCompletedTripleTensorRight K a b d c i.1 i.2)) := by
  refine (originalCompletedTripleProductRing_isPushout c i a b d).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (originalSixCompletedTripleProductEquiv K a b d c i.1 i.2).toCommRingCatIso ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext (originalSixCompletedTensorTripleLeft_compare K a b d c i.1 i.2)
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext (originalSixCompletedTensorTripleRight_compare K a b d c i.1 i.2)

#print axioms originalCompletedTripleProductRing_isPushout
#print axioms originalCompletedTripleTensorRing_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSixCompletedNativePairRoster
