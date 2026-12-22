import D5ActualOriginalOldFibreFactor
import D5ActualMarkedP1StandardBaseComposition
import D5ActualOriginalClosedFactorReadsOld

/-! The factor defined through the genuine old Raw origin is the
same map computed through the two completed scalar changes. Both
projections are checked against the actual P1 pullback, not just
an affine-coordinate read. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor HROriginalPublishedIndependentCompleted
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualOldFibre_originalClosedFactor_eq_completedFactor (j : P1Slot) :
    actualOldFibre_originalClosedFactor K c i hi j = actualCompletedClosedFactor K c i hi j := by
  apply (lineStandardBaseChange_isPullback (originalOldRawClosedVertexScalar K)).hom_ext
  · rw [actualOldFibre_originalClosedFactor_reads_raw,
      ← actualCompletedAmbientBaseRead_residue_is_old_vertex K c i hi,
      ← lineStandardBaseChangeMap_comp_actual (completedAmbientBaseRead K c i hi) (residue c)]
    simpa only [actualCompletedKappaToIndependentOld, publishedIndependentCompletedForgetToOld,
      Category.assoc] using (actualCompletedClosedFactor_reads_original K c i hi j).symm
  · rw [actualOldFibre_originalClosedFactor_reads_ground, actualCompletedClosedFactor_reads_field]

#print axioms actualOldFibre_originalClosedFactor_eq_completedFactor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
end
