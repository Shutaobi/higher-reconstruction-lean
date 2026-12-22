import D5ActualOriginalCompletedClosedFactor
import HROriginalKMIndependentOldRawIso

/-! The genuine closed-fibre projection to the original marked line
reads the original ambient projection after forgetting both scalars. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor
open HROriginalPublishedNamedFibre HROriginalPublishedIndependentCompleted
open HROriginalPublishedCompletedOverPolynomial HROriginalKMIndependentOldRawAtlas
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualCompletedStandardFactor_reads_original (j : P1Slot) :
    completedAmbientStandardFactor K c i hi j ≫
      lineStandardBaseChangeMap (completedAmbientBaseRead K c i hi) =
        completedOriginalAmbientToOld K c i hi ≫ rawAmbientToLine K j := by
  rw [completedAmbientStandardFactor, Category.assoc]
  change completedAmbientFactor K c i hi j ≫
    (markedP1PulledToStandard (completedAmbientBaseRead K c i hi) ≫
      lineStandardBaseChangeMap (completedAmbientBaseRead K c i hi)) = _
  rw [markedP1PulledToStandard_old, completedAmbientFactor_reads_old]

theorem actualCompletedClosedFactor_reads_original (j : P1Slot) :
    actualCompletedClosedFactor K c i hi j ≫ lineStandardBaseChangeMap (residue c) ≫
      lineStandardBaseChangeMap (completedAmbientBaseRead K c i hi) =
        publishedCompletedFieldFibre_toGraph K c i hi (residue c) ≫
          publishedIndependentCompletedForgetToOld K c i hi ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j := by
  rw [← Category.assoc, actualCompletedClosedFactor_reads_completed]
  simp only [Category.assoc, actualCompletedStandardFactor_reads_original]
  rw [← Category.assoc (publishedCompletedIntoAmbient K c i hi) (completedOriginalAmbientToOld K c i hi),
    publishedCompletedIntoAmbient_reads_old, Category.assoc]

#print axioms actualCompletedStandardFactor_reads_original
#print axioms actualCompletedClosedFactor_reads_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
end
