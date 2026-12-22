import HROriginalKMPublishedCompletedClosedResidueScalar
import HROriginalKMPullbackIsoChangeTest

/-! Exact actual closed-fibre test for the classical top-degree
base-change theorem, using the canonical residue field at m_c.
The original scalar-K fibre (the actual O Čech computation) is
identified with the canonical fibre over the same completed pi. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalKMPrincipalRingScheme HROriginalPublishedIndependentCompleted
open HigherReconstruction.HROriginalKMPullbackIsoChangeTest
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev actualCompletedMaxResidueRead : Local.BaseRing c →+*
    OriginalCompletedResidueField c (originalCompletedClosedResiduePoint c) :=
  originalCompletedResidueRead c (originalCompletedClosedResiduePoint c)

def actualCompletedClosedResidueSpecIso :
    Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of (OriginalCompletedResidueField c (originalCompletedClosedResiduePoint c))) :=
  exactSpecRingEquiv (originalCompletedClosedResidueGroundEquiv c)

theorem actualCompletedClosedResidueSpecIso_reads :
    (actualCompletedClosedResidueSpecIso K c).hom ≫ exactSpecMap (actualCompletedMaxResidueRead K c) =
      exactSpecMap (residue c) := by
  change Spec.map (CommRingCat.ofHom (originalCompletedClosedResidueGroundEquiv c).toRingHom) ≫
       Spec.map (CommRingCat.ofHom (actualCompletedMaxResidueRead K c)) = Spec.map (CommRingCat.ofHom (residue c))
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,originalCompletedClosedResidueGroundEquiv_scalar c]

def actualCompletedClosedFibreResidueComparison :
    Compatibility (publishedCompletedFieldFibre_toGraph K c i hi (residue c))
      (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (publishedCompletedFieldFibre_toGraph K c i hi (actualCompletedMaxResidueRead K c))
      (publishedCompletedFieldFibre_toField K c i hi (actualCompletedMaxResidueRead K c))
      (actualCompletedClosedResidueSpecIso K c) :=
  comparePullbacks (publishedCompletedFieldFibre_isPullback K c i hi (residue c))
    (publishedCompletedResidueFibre_isPullback K c i hi (originalCompletedClosedResiduePoint c))
    (actualCompletedClosedResidueSpecIso K c) (actualCompletedClosedResidueSpecIso_reads K c)

abbrev actualCompletedClosedFibreResidueIso :
    publishedCompletedFieldFibre K c i hi (residue c) ≅
      publishedCompletedResidueFibre K c i hi (originalCompletedClosedResiduePoint c) :=
  (actualCompletedClosedFibreResidueComparison K c i hi).iso

theorem actualCompletedClosedFibreResidueIso_over_contraction :
    (actualCompletedClosedFibreResidueIso K c i hi).hom ≫
      publishedCompletedFieldFibre_toGraph K c i hi (actualCompletedMaxResidueRead K c) =
        publishedCompletedFieldFibre_toGraph K c i hi (residue c) :=
  (actualCompletedClosedFibreResidueComparison K c i hi).hom_left

theorem actualCompletedClosedFibreResidueIso_over_residue :
    (actualCompletedClosedFibreResidueIso K c i hi).hom ≫
      publishedCompletedFieldFibre_toField K c i hi (actualCompletedMaxResidueRead K c) =
        publishedCompletedFieldFibre_toField K c i hi (residue c) ≫ (actualCompletedClosedResidueSpecIso K c).hom :=
  (actualCompletedClosedFibreResidueComparison K c i hi).hom_right

#print axioms actualCompletedClosedResidueSpecIso_reads
#print axioms actualCompletedClosedFibreResidueIso_over_contraction
#print axioms actualCompletedClosedFibreResidueIso_over_residue
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
