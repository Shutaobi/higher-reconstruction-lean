import D5ActualOriginalFieldFibreOldRead
import HROriginalKMPublishedCompletedNamedFibreCover
import HROriginalKMPublishedCompletedOverPolynomial

/-! The old-arrow reading on the genuine published affine fibre
windows uses the same original chart inclusion, not an arbitrary
map to an affine model of the contraction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalKMPrincipalRingScheme
open HROriginalPublishedCompletedSixAtlas HROriginalPublishedCompletedOverPolynomial
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMSixCompletedAffineWirePullbacks
open HROriginalKMSixCompletedGlueTriple HROriginalKMSixArcPairPrincipal HROriginalKMSixCompletedToArc
open HROriginalKMSixArcToOld
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualPublishedClosedFibreChart_reads_original (a : Option (Fin 5)) :
    publishedCompletedNamedFibreChartIncl K c i hi (residue c) a ≫
      publishedCompletedFieldFibre_toGraph K c i hi (residue c) ≫
        publishedIndependentCompletedForgetToOld K c i hi =
      exactSpecMap (originalChartFieldFibre_oldWireRead c (originalSixSurfaceWhole K a) i hi (residue c)) ≫
        originalSixChartIntoIndependentOld K a := by
  have hF := (publishedCompletedNamedFibreChart_isPullback K c i hi (residue c) a).w
  have hC :
      publishedCompletedSixIncl K c i hi a ≫ publishedIndependentCompletedForgetToOld K c i hi =
        completedSixChartToOld K c i hi a ≫ originalSixChartIntoIndependentOld K a :=
    (publishedCompletedSixIncl_old_pullback K c i hi a).w
  rw [← Category.assoc, hF, Category.assoc, hC, ← Category.assoc]
  exact congrArg (· ≫ originalSixChartIntoIndependentOld K a)
    (actualOriginalFieldFibre_completed_reads_old c (originalSixSurfaceWhole K a) i hi (residue c))

#print axioms actualPublishedClosedFibreChart_reads_original
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
end
