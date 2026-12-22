import HROriginalKMPublishedCompletedAmbientStandardProduct
import HROriginalKMPublishedCompletedGraphIntoAmbient
import HROriginalKMPublishedCompletedNamedFibreCover

/-! Take each of the original completed projective projections to the
same marked closed fibre. The field-side arrow has the literal closed
scalar, not the separate t=0 surface scalar. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor
open HROriginalPublishedNamedFibre
open HROriginalPublishedIndependentCompleted
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def actualCompletedClosedFactor (j : P1Slot) :
    publishedCompletedFieldFibre K c i hi (residue c) ⟶ markedP1 K :=
  (lineStandardBaseChange_isPullback (residue c)).lift
    (publishedCompletedFieldFibre_toGraph K c i hi (residue c) ≫
      publishedCompletedIntoAmbient K c i hi ≫ completedAmbientStandardFactor K c i hi j)
    (publishedCompletedFieldFibre_toField K c i hi (residue c))
    (by
      simp only [Category.assoc, completedAmbientStandardFactor_overBase,
        publishedCompletedIntoAmbient_reads_target]
      exact (publishedCompletedFieldFibre_isPullback K c i hi (residue c)).w)

theorem actualCompletedClosedFactor_reads_completed (j : P1Slot) :
    actualCompletedClosedFactor K c i hi j ≫ lineStandardBaseChangeMap (residue c) =
      publishedCompletedFieldFibre_toGraph K c i hi (residue c) ≫
        publishedCompletedIntoAmbient K c i hi ≫ completedAmbientStandardFactor K c i hi j :=
  (lineStandardBaseChange_isPullback (residue c)).lift_fst _ _ _

theorem actualCompletedClosedFactor_reads_field (j : P1Slot) :
    actualCompletedClosedFactor K c i hi j ≫ lineToBase K =
      publishedCompletedFieldFibre_toField K c i hi (residue c) :=
  (lineStandardBaseChange_isPullback (residue c)).lift_snd _ _ _

#print axioms actualCompletedClosedFactor_reads_completed
#print axioms actualCompletedClosedFactor_reads_field
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
end
