import D5ActualCompletedKappaOverOldOrigin
import D5ActualIndependentOldZeroOverCartan

/-! The actual κ fibre inside the computed completed contraction
is the exact exceptional fibre of the distinct independent old
Cartan-zero geometry at its fixed polynomial origin. This
identifies the schemes with their projections before passing
to reduced components or point sets. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalKMIndependentOldRawAtlas HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def actualCompletedKappaToIndependentOldZero :
    publishedCompletedFieldFibre K c i hi (residue c) ⟶ independentOldZeroCartanScheme K :=
  (independentOldZeroCartan_isPullback K).lift (actualCompletedKappaToIndependentOld K c i hi)
    (publishedCompletedFieldFibre_toField K c i hi (residue c) ≫ independentOldZeroClosedOriginPoint K) (by
      simpa only [Category.assoc] using (actualCompletedKappa_overWire_through_oldOrigin K c i hi).w)

theorem actualCompletedKappaToIndependentOldZero_reads_old :
    actualCompletedKappaToIndependentOldZero K c i hi ≫ independentOldZeroCartanToOld K =
      actualCompletedKappaToIndependentOld K c i hi :=
  (independentOldZeroCartan_isPullback K).lift_fst _ _ _

theorem actualCompletedKappaToIndependentOldZero_reads_base :
    actualCompletedKappaToIndependentOldZero K c i hi ≫ independentOldZeroCartanToBase K =
      publishedCompletedFieldFibre_toField K c i hi (residue c) ≫ independentOldZeroClosedOriginPoint K :=
  (independentOldZeroCartan_isPullback K).lift_snd _ _ _

theorem actualCompletedKappa_independentOldZero_isPullback :
    IsPullback (actualCompletedKappaToIndependentOldZero K c i hi)
      (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (independentOldZeroCartanToBase K) (independentOldZeroClosedOriginPoint K) := by
  have outer : IsPullback (actualCompletedKappaToIndependentOldZero K c i hi ≫ independentOldZeroCartanToOld K)
      (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (independentOldRawWireProjection K)
      (independentOldZeroClosedOriginPoint K ≫ exactSpecMap (originalWireZeroCartanQuotient K)) := by
    rw [actualCompletedKappaToIndependentOldZero_reads_old]
    exact actualCompletedKappa_overWire_through_oldOrigin K c i hi
  exact outer.of_right (actualCompletedKappaToIndependentOldZero_reads_base K c i hi)
    (independentOldZeroCartan_isPullback K)

#print axioms actualCompletedKappaToIndependentOldZero_reads_old
#print axioms actualCompletedKappaToIndependentOldZero_reads_base
#print axioms actualCompletedKappa_independentOldZero_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
