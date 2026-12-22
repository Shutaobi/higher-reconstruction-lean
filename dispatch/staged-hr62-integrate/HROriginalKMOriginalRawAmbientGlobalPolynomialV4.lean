import HROriginalKMOriginalRawAmbientPairPolynomial
import HROriginalKMOriginalRawGraphIntoAmbient
import HROriginalKMNativeGlueDescend

/-! The independently glued original ambient has the global map to
the literal original polynomial contraction space. Descend directly
on its already checked literal Scheme.GlueData, with the very same
two ordered original overlap legs. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMRawAllExactPullbacks HROriginalKMNativeGlueDescend
universe u
variable (K : Type u) [Field K]

private def originalRawAmbientPolynomialMap (a : (literalOriginalRawAmbientGlueData K).J) :
    (literalOriginalRawAmbientGlueData K).U a ⟶ originalRawContractionPolynomialSpec K :=
  originalRawAmbientChartToPolynomial K

private theorem originalRawAmbientPolynomial_compat (a b : (literalOriginalRawAmbientGlueData K).J) :
    (literalOriginalRawAmbientGlueData K).f a b ≫ originalRawAmbientPolynomialMap K a =
      ((literalOriginalRawAmbientGlueData K).t a b ≫ (literalOriginalRawAmbientGlueData K).f b a) ≫
        originalRawAmbientPolynomialMap K b := by
  change originalRawAmbientPairIncl K a.down b.down ≫ originalRawAmbientChartToPolynomial K =
    (originalRawAmbientPairSwitch K a.down b.down ≫ originalRawAmbientPairIncl K b.down a.down) ≫
      originalRawAmbientChartToPolynomial K
  rw [Category.assoc]
  exact (originalRawAmbientPair_over_poly K a.down b.down).symm

def originalRawAmbientToPolynomial : literalOriginalRawAmbient K ⟶ originalRawContractionPolynomialSpec K :=
  nativeGlueDescend (literalOriginalRawAmbientGlueData K) (originalRawAmbientPolynomialMap K)
    (originalRawAmbientPolynomial_compat K)

theorem originalRawAmbientToPolynomial_reads (a : OriginalPublishedFrameIndex) :
    literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) ≫ originalRawAmbientToPolynomial K =
      originalRawAmbientChartToPolynomial K :=
  nativeGlueDescend_reads (literalOriginalRawAmbientGlueData K) (originalRawAmbientPolynomialMap K)
    (originalRawAmbientPolynomial_compat K) ⟨asOriginalRawProjectiveFrame a⟩

#print axioms originalRawAmbientToPolynomial_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
