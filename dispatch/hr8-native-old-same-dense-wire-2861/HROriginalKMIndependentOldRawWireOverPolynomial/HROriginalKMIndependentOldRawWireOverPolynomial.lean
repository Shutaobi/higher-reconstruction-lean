import HROriginalKMIndependentOldRawWire
import HROriginalKMOriginalRawAmbientGlobalPolynomial
import HROriginalKMOriginalRawGraphChartOverPolynomial

/-! Read the independently constructed old wire projection through
the original equation quotient into the fixed polynomial ambient.
The equality holds on the actual old Scheme global morphisms. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
open HROriginalKMMonoFamilyAtlas HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientGlue
open HROriginalKMRawAllExactPullbacks HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem independentOldRawWireProjection_over_polynomial :
    independentOldRawWireProjection K ≫ originalWireSurfaceToPolynomial K =
      independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K := by
  apply (independentOldRawAtlas K).gluedCover.hom_ext
  intro a
  change independentOldRawChartIncl K a.down ≫
      (independentOldRawWireProjection K ≫ originalWireSurfaceToPolynomial K) =
    independentOldRawChartIncl K a.down ≫ (independentOldRawInAmbient K ≫ originalRawAmbientToPolynomial K)
  calc
    _ = independentOldRawChartWire K a.down ≫ originalWireSurfaceToPolynomial K := by
      rw [← Category.assoc, independentOldRawWireProjection_reads]
    _ = originalRawFrameClosureInclusion K a.down.1 a.down.2 ≫ originalRawAmbientChartToPolynomial K :=
      (originalRawGraphChart_over_polynomial K a.down.1 a.down.2).symm
    _ = _ := by
      rw [← Category.assoc, independentOldRawChartIncl_over, independentOldRawFrameInAmbient, Category.assoc]
      exact congrArg (fun m => originalRawFrameClosureInclusion K a.down.1 a.down.2 ≫ m)
        (originalRawAmbientToPolynomial_reads K a.down).symm

#print axioms independentOldRawWireProjection_over_polynomial
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMIndependentOldRawAtlas
