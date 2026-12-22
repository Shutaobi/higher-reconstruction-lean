import D5ActualCompletedStructureScalarHartogs
import HROriginalKMPublishedIndependentCompleted

/-! Read the actual completed scalar comparison on the independently
glued published original model. The comparison is via its exact
isomorphism over the same R_c, not a replacement of the marked base. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedGlued HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

private def publishedCompletesToNativeStructureSections :
    (publishedIndependentCompleted K c i hi).presheaf.obj
      (op (⊤ : (publishedIndependentCompleted K c i hi).Opens)) ≃+*
      (originalSixCompletedGlued K c i hi).presheaf.obj
      (op (⊤ : (originalSixCompletedGlued K c i hi).Opens)) :=
  (Scheme.Γ.mapIso (nativeToPublishedIndependentCompleted K c i hi).op).commRingCatIsoToRingEquiv

theorem nativeD5PublishedCompletedStructureSectionComparison_reads (r : Local.BaseRing c) :
    publishedCompletesToNativeStructureSections K c i hi
      (nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi) r) =
    nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi) r := by
  let R := CommRingCat.of (Local.BaseRing c)
  let q := publishedIndependentCompletedContraction K c i hi
  let π := originalSixCompletedContraction K c i hi
  let e := (nativeToPublishedIndependentCompleted K c i hi).hom
  have square : e ≫ q = π ≫ Spec.map (𝟙 R) := by
    rw [Functor.map_id, Category.comp_id]
    exact nativeToPublishedIndependentCompleted_reads_contraction K c i hi
  have read := nativeActualContractionGammaHom_natural q π e (𝟙 R) square r
  exact read

def nativeD5PublishedCompletedScalarGamma_ringEquiv :
    Local.BaseRing c ≃+* (publishedIndependentCompleted K c i hi).presheaf.obj
      (op (⊤ : (publishedIndependentCompleted K c i hi).Opens)) :=
  (nativeD5CompletedScalarGamma_ringEquiv K c i hi).trans
    (publishedCompletesToNativeStructureSections K c i hi).symm

theorem nativeD5PublishedCompletedScalarGamma_ringEquiv_reads (r : Local.BaseRing c) :
    nativeD5PublishedCompletedScalarGamma_ringEquiv K c i hi r =
      nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi) r := by
  let e := publishedCompletesToNativeStructureSections K c i hi
  apply e.injective
  change e (e.symm (nativeD5CompletedScalarGamma_ringEquiv K c i hi r)) = _
  rw [e.apply_symm_apply, nativeD5CompletedScalarGamma_ringEquiv_reads]
  exact (nativeD5PublishedCompletedStructureSectionComparison_reads K c i hi r).symm

#print axioms nativeD5PublishedCompletedStructureSectionComparison_reads
#print axioms nativeD5PublishedCompletedScalarGamma_ringEquiv_reads
end HigherReconstruction.D5ActualAffine
end
