import HROriginalKMOriginalRawAmbientPairPolynomial
import HROriginalKMOriginalRawGraphGlobalClosed

/-! The independently glued original ambient has the global map to
the literal original polynomial contraction space. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open HROriginalKMOriginalRawAmbientGlue HROriginalKMOriginalRawGraphIntoAmbient
open HROriginalKMOriginalRawGraphGlobalClosed HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem originalRawAmbientPolynomial_compat (a b : OriginalPublishedFrameIndex) :
    pullback.fst ((literalOriginalAmbientOpenCover K).f a) ((literalOriginalAmbientOpenCover K).f b) ≫
      originalRawAmbientChartToPolynomial K =
    pullback.snd ((literalOriginalAmbientOpenCover K).f a) ((literalOriginalAmbientOpenCover K).f b) ≫
      originalRawAmbientChartToPolynomial K :=
  originalRawAmbientPair_projections_poly K (asOriginalRawProjectiveFrame a) (asOriginalRawProjectiveFrame b)

def originalRawAmbientToPolynomial : literalOriginalRawAmbient K ⟶ originalRawContractionPolynomialSpec K :=
  (literalOriginalAmbientOpenCover K).glueMorphisms (fun _ => originalRawAmbientChartToPolynomial K)
    (originalRawAmbientPolynomial_compat K)

theorem originalRawAmbientToPolynomial_reads (a : OriginalPublishedFrameIndex) :
    literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) ≫ originalRawAmbientToPolynomial K =
      originalRawAmbientChartToPolynomial K :=
  (literalOriginalAmbientOpenCover K).ι_glueMorphisms _ (originalRawAmbientPolynomial_compat K) a

#print axioms originalRawAmbientToPolynomial_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
