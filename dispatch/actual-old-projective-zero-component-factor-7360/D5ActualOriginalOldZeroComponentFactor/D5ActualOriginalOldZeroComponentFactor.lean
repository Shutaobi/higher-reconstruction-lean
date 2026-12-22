import D5ActualCompletedKappaIndependentOldZero
import D5ActualOriginalClosedFactorReadsOld
import D5ActualOriginalKMComponentFactorProjection

/-! The chosen five normalized exceptional components see the
same five relative projective factors on the independent old
Cartan-zero model. This is a literal map equality, before a
named pullback O(1) or a statement about a chosen bundle U. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalPublishedCompletedAmbient HROriginalPublishedIndependentCompleted
open HROriginalKMIndependentOldRawAtlas HROriginalRawAmbientFiveFactor HROriginalKMMarkedP1
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualKMClosedComponent_reads_originalOldFactor (j a : Option (Fin 4)) :
    (actualKMComponentLineToClosed K c i hi a ≫ actualCompletedKappaToIndependentOldZero K c i hi) ≫
      independentOldZeroCartanToOld K ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j =
    actualKMComponentFactorProjection K c i hi j a ≫ lineStandardBaseChangeMap (residue c) ≫
      lineStandardBaseChangeMap (completedAmbientBaseRead K c i hi) := by
  let l := actualKMComponentLineToClosed K c i hi a
  have ho :
      (l ≫ actualCompletedKappaToIndependentOldZero K c i hi) ≫ independentOldZeroCartanToOld K ≫
        independentOldRawInAmbient K ≫ rawAmbientToLine K j =
      l ≫ (actualCompletedKappaToIndependentOldZero K c i hi ≫ independentOldZeroCartanToOld K) ≫
        independentOldRawInAmbient K ≫ rawAmbientToLine K j := by
    simp only [Category.assoc]
  change (l ≫ actualCompletedKappaToIndependentOldZero K c i hi) ≫ _ = _
  rw [ho, actualCompletedKappaToIndependentOldZero_reads_old]
  have h := congrArg (fun g => l ≫ g) (actualCompletedClosedFactor_reads_original K c i hi j).symm
  simpa only [l, actualKMComponentFactorProjection, actualCompletedKappaToIndependentOld,
    publishedIndependentCompletedForgetToOld, Category.assoc] using h

#print axioms actualKMClosedComponent_reads_originalOldFactor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
