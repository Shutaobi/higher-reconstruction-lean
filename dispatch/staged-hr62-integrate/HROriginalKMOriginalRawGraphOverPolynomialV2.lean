import HROriginalKMOriginalRawAmbientGlobalPolynomial
import HROriginalKMOriginalRawGraphChartOverPolynomial

/-! The actual geometric graph model maps over its original wire
contraction: the ambient polynomial projection recovers the actual
native six-chart contraction after the original equation quotient. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open HROriginalSecondSixthGlue HROriginalKMRawOriginalCoversSix HROriginalKMRawAllNativeGlue
open HROriginalKMOriginalRawGraphIntoAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalRawGraph_over_polynomial :
    originalRawGraphToGluedAmbient K ≫ originalRawAmbientToPolynomial K =
      HROriginalKMNamedSixFaithfulTarget.originalSixWireProjection K ≫ originalWireSurfaceToPolynomial K := by
  apply (actualRawFramesCoverSix K).hom_ext
  intro a
  change actualRawFrameIntoSix K a.1 a.2 ≫
      (originalRawGraphToGluedAmbient K ≫ originalRawAmbientToPolynomial K) =
    actualRawFrameIntoSix K a.1 a.2 ≫ (HROriginalKMNamedSixFaithfulTarget.originalSixWireProjection K ≫ originalWireSurfaceToPolynomial K)
  calc
    _ = originalRawFrameClosureInclusion K a.1 a.2 ≫ originalRawAmbientChartToPolynomial K := by
      rw [← Category.assoc, originalRawGraphToGluedAmbient_reads, originalRawFrameToGluedAmbient,
        Category.assoc, originalRawAmbientToPolynomial_reads]
    _ = _ := by
      rw [← Category.assoc, actualRawFrameIntoSix_native_surface]
      exact originalRawGraphChart_over_polynomial K a.1 a.2

#print axioms originalRawGraph_over_polynomial
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
