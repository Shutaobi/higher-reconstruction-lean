import HROriginalKMClosedNormalizationFieldCover
import HROriginalKMPublishedCompletedNamedFibrePair

/-! The actual first projection of an affine field test of an
original closed-fibre pair lies on an original marked component.
The resulting equality is of whole scheme maps, not only points. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal HROriginalKMPrincipalRingScheme
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualFieldPairReadRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

theorem publishedClosedFibrePair_fieldReadsThroughMarkedComponent {F : Type u} [Field F]
    (a b : Option (Fin 5)) (m : originalSixFieldPair K c i hi (residue c) a b →+* F) :
    ∃ (j : Fin 5) (t : Spec (CommRingCat.of F) ⟶ markedP1 K),
      t ≫ closedVActualComponent K c i hi j =
        exactSpecMap m ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a b ≫
          publishedCompletedNamedFibreChartIncl K c i hi (residue c) a := by
  let f := originalSixFieldPairFst K c i hi (residue c) a b
  have hf : exactSpecMap (m.comp f) = exactSpecMap m ≫
      publishedCompletedNamedFibrePairFst K c i hi (residue c) a b := by
    change Spec.map (CommRingCat.ofHom (m.comp f)) =
      Spec.map (CommRingCat.ofHom m) ≫ Spec.map (CommRingCat.ofHom f)
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨j,t,ht⟩ := publishedClosedFibreFieldReadsThroughMarkedComponent K c i hi a (m.comp f)
  exact ⟨j,t,ht.trans (by rw [hf,Category.assoc])⟩

#print axioms publishedClosedFibrePair_fieldReadsThroughMarkedComponent
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
