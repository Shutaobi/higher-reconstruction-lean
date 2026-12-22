import HROriginalKMPublishedRawCompletedExtendedQuotientSpec
import HROriginalKMPublishedRawFrameCompletedAtlas
import HROriginalKMPullbackTransportInv

/-! Both ordered projections of every true overlap in the completed
original 32-frame cover, expressed on the extended quotient charts;
the marked ambient and original old projection maps are literal. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open HROriginalPublishedRawFrameCompletedSpec HROriginalPublishedRawFrameCompletedAtlas
open HROriginalPublishedIndependentCompleted HROriginalKMRawAllExactPullbacks
open HROriginalKMPrincipalRingScheme HROriginalKMPullbackTransportInv
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
attribute [local instance] oldKernelAmbientRing oldKernelDenseRing oldKernelCutRing

abbrev completedExtendedQuotientChart (a : OriginalPublishedFrameIndex) : Scheme.{u} :=
  Spec (CommRingCat.of (PublishedRawCompletedExtendedQuotient K c i hi a))

local notation "ccover" => publishedRawFrameCompletedCover K c i hi
local notation "eqChart" => publishedRawCompletedExtendedQuotientSpecIso K c i hi

abbrev completedRawActualOverlap (a b : OriginalPublishedFrameIndex) : Scheme.{u} :=
  pullback ((ccover).f a) ((ccover).f b)

def completedExtendedQuotientChartIncl (a : OriginalPublishedFrameIndex) :
    completedExtendedQuotientChart K c i hi a ⟶ publishedIndependentCompleted K c i hi :=
  (eqChart a).inv ≫ (ccover).f a

def completedExtendedQuotientOverlapLeft (a b : OriginalPublishedFrameIndex) :
    completedRawActualOverlap K c i hi a b ⟶ completedExtendedQuotientChart K c i hi a :=
  pullback.fst ((ccover).f a) ((ccover).f b) ≫ (eqChart a).hom

def completedExtendedQuotientOverlapRight (a b : OriginalPublishedFrameIndex) :
    completedRawActualOverlap K c i hi a b ⟶ completedExtendedQuotientChart K c i hi b :=
  pullback.snd ((ccover).f a) ((ccover).f b) ≫ (eqChart b).hom

theorem completedExtendedQuotientOverlap_cartesian (a b : OriginalPublishedFrameIndex) :
    IsPullback (completedExtendedQuotientOverlapLeft K c i hi a b)
      (completedExtendedQuotientOverlapRight K c i hi a b)
      (completedExtendedQuotientChartIncl K c i hi a) (completedExtendedQuotientChartIncl K c i hi b) := by
  refine pullback_transport_from_inverse (IsPullback.of_hasPullback ((ccover).f a) ((ccover).f b))
    (Iso.refl _) (eqChart a).symm (eqChart b).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [completedExtendedQuotientOverlapLeft, Iso.refl_hom, Category.id_comp,
      Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [completedExtendedQuotientOverlapRight, Iso.refl_hom, Category.id_comp,
      Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · simp only [completedExtendedQuotientChartIncl, Iso.symm_hom, Iso.refl_hom, Category.comp_id]
  · simp only [completedExtendedQuotientChartIncl, Iso.symm_hom, Iso.refl_hom, Category.comp_id]

theorem completedExtendedQuotientOverlap_left_ambient (a b : OriginalPublishedFrameIndex) :
    completedExtendedQuotientOverlapLeft K c i hi a b ≫ exactSpecMap (Ideal.Quotient.mk (publishedRawCompletedExtendedIdeal K c i hi a)) =
      pullback.fst ((ccover).f a) ((ccover).f b) ≫ publishedRawCompletedChartIntoMarkedAffine K c i hi a := by
  rw [completedExtendedQuotientOverlapLeft, Category.assoc, publishedRawCompletedExtendedQuotientSpecIso_ambient]

theorem completedExtendedQuotientOverlap_left_old (a b : OriginalPublishedFrameIndex) :
    completedExtendedQuotientOverlapLeft K c i hi a b ≫ exactSpecMap (publishedRawCompletedExtendedQuotientFromOld K c i hi a) =
      pullback.fst ((ccover).f a) ((ccover).f b) ≫ publishedRawFrameCompletedToOld K c i hi a := by
  rw [completedExtendedQuotientOverlapLeft, Category.assoc, publishedRawCompletedExtendedQuotientSpecIso_old]

theorem completedExtendedQuotientOverlap_right_ambient (a b : OriginalPublishedFrameIndex) :
    completedExtendedQuotientOverlapRight K c i hi a b ≫ exactSpecMap (Ideal.Quotient.mk (publishedRawCompletedExtendedIdeal K c i hi b)) =
      pullback.snd ((ccover).f a) ((ccover).f b) ≫ publishedRawCompletedChartIntoMarkedAffine K c i hi b := by
  rw [completedExtendedQuotientOverlapRight, Category.assoc, publishedRawCompletedExtendedQuotientSpecIso_ambient]

theorem completedExtendedQuotientOverlap_right_old (a b : OriginalPublishedFrameIndex) :
    completedExtendedQuotientOverlapRight K c i hi a b ≫ exactSpecMap (publishedRawCompletedExtendedQuotientFromOld K c i hi b) =
      pullback.snd ((ccover).f a) ((ccover).f b) ≫ publishedRawFrameCompletedToOld K c i hi b := by
  rw [completedExtendedQuotientOverlapRight, Category.assoc, publishedRawCompletedExtendedQuotientSpecIso_old]

#print axioms completedExtendedQuotientOverlap_cartesian
#print axioms completedExtendedQuotientOverlap_left_ambient
#print axioms completedExtendedQuotientOverlap_right_ambient
#print axioms completedExtendedQuotientOverlap_left_old
#print axioms completedExtendedQuotientOverlap_right_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
