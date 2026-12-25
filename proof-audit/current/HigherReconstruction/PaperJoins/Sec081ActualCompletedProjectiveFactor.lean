import HROriginalKMPublishedCompletedGraphClosed
import HROriginalKMPublishedCompletedAmbientStandardProduct

/-! The exact completed original contraction has a closed immersion into a
literal product of five standard relative lines; no projective ambient is
chosen externally.  Stacks 01WD iterated four times is the ordinary Segre
application. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedCompletedAmbient HROriginalPublishedIndependentCompleted
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFactor
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

/-- Exact geometric projectivity certificate: a closed immersion into the
relative product of five standard projective lines, over the actual target.
The product property is stated by all test schemes, not by a named
geometry flag or by a product of point sets. -/
theorem actualCompletedContraction_closedFiveLineFactorization81 :
    ∃ (A : Scheme.{u})
      (j : publishedIndependentCompleted K c i hi ⟶ A)
      (π : A ⟶ lineBase (Local.BaseRing c))
      (g : P1Slot → (A ⟶ markedP1 (Local.BaseRing c))),
      j ≫ π = publishedIndependentCompletedContraction K c i hi ∧
      Topology.IsClosedEmbedding j.base ∧
      (∀ x, Function.Surjective (j.stalkMap x).hom) ∧
      (∀ q, g q ≫ lineToBase (Local.BaseRing c) = π) ∧
      (∀ (W : Scheme.{u}) (p : W ⟶ lineBase (Local.BaseRing c))
        (f : P1Slot → (W ⟶ markedP1 (Local.BaseRing c))),
        (∀ q, f q ≫ lineToBase (Local.BaseRing c) = p) →
        ∃! l : W ⟶ A, l ≫ π = p ∧ ∀ q, l ≫ g q = f q) := by
  refine ⟨completedOriginalAmbient K c i hi,
    publishedCompletedIntoAmbient K c i hi,
    completedOriginalAmbientToBase K c i hi,
    completedAmbientStandardFactor K c i hi, ?_, ?_, ?_, ?_, ?_⟩
  · exact publishedCompletedIntoAmbient_reads_target K c i hi
  · exact publishedCompletedGraphGloballyClosed K c i hi
  · exact publishedCompletedGraph_all_stalk_surj K c i hi
  · exact completedAmbientStandardFactor_overBase K c i hi
  · intro W p f h
    exact completedOriginalAmbient_is_standardRelativeProduct K c i hi p f h

#print axioms actualCompletedContraction_closedFiveLineFactorization81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
