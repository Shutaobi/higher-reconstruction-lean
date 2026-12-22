import HROriginalKMPublishedCompletedAmbientGlobal
import HROriginalKMPublishedCompletedOverPolynomial

/-! The independent completed graph's canonical arrow into the genuine
base-changed old projective ambient. It is the categorical pullback
of the same original closed graph arrow. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalPublishedIndependentCompleted HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedCompletedOverPolynomial HROriginalKMOriginalRawAmbientOverPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def publishedCompletedIntoAmbient :
    publishedIndependentCompleted K c i hi ⟶ completedOriginalAmbient K c i hi :=
  (completedOriginalAmbient_isPullback K c i hi).lift
    (publishedIndependentCompletedForgetToOld K c i hi ≫ independentOldRawInAmbient K)
    (publishedIndependentCompletedContraction K c i hi)
    (by rw [Category.assoc, publishedIndependentCompleted_ambient_polynomial_read])

theorem publishedCompletedIntoAmbient_reads_old :
    publishedCompletedIntoAmbient K c i hi ≫ completedOriginalAmbientToOld K c i hi =
      publishedIndependentCompletedForgetToOld K c i hi ≫ independentOldRawInAmbient K :=
  (completedOriginalAmbient_isPullback K c i hi).lift_fst _ _ _

theorem publishedCompletedIntoAmbient_reads_target :
    publishedCompletedIntoAmbient K c i hi ≫ completedOriginalAmbientToBase K c i hi =
      publishedIndependentCompletedContraction K c i hi :=
  (completedOriginalAmbient_isPullback K c i hi).lift_snd _ _ _

theorem publishedCompletedIntoAmbient_isPullback :
    IsPullback (publishedCompletedIntoAmbient K c i hi) (publishedIndependentCompletedForgetToOld K c i hi)
      (completedOriginalAmbientToOld K c i hi) (independentOldRawInAmbient K) := by
  have h : IsPullback (publishedIndependentCompletedForgetToOld K c i hi)
      (publishedCompletedIntoAmbient K c i hi ≫ completedOriginalAmbientToBase K c i hi)
      (independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K)
      (publishedCompletionToOriginalPolynomial K c i hi) := by
    rw [publishedCompletedIntoAmbient_reads_target]
    exact publishedIndependentCompleted_over_originalPolynomial_isPullback K c i hi
  exact (IsPullback.of_bot h (publishedCompletedIntoAmbient_reads_old K c i hi).symm
    (completedOriginalAmbient_isPullback K c i hi)).flip

#print axioms publishedCompletedIntoAmbient_reads_old
#print axioms publishedCompletedIntoAmbient_reads_target
#print axioms publishedCompletedIntoAmbient_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
