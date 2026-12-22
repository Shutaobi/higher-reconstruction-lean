import HROriginalKMOriginalRawAmbientOverPolynomial
import HROriginalKMOriginalRawGraphGlobalClosed

/-! The independently glued original raw ambient has its own map
to the literal polynomial contraction space, by its original
projective overlap transitions. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientPairAlignment HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMRawOriginalCoversSix HROriginalKMRawAllExactPullbacks
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem originalRawAmbientPair_over_poly (a b : RawOriginalProjectiveFrame) :
    originalRawAmbientPairSwitch K a b ≫ originalRawAmbientPairIncl K b a ≫ originalRawAmbientChartToPolynomial K =
      originalRawAmbientPairIncl K a b ≫ originalRawAmbientChartToPolynomial K := by
  rw [← Category.assoc, originalRawAmbientPair_right_read, Category.assoc]
  exact originalRawAmbientExactSwitch_over_poly K a b
    (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1

private theorem originalRawAmbientPolynomial_compat (a b : OriginalPublishedFrameIndex) :
    pullback.fst ((literalOriginalAmbientOpenCover K).f a) ((literalOriginalAmbientOpenCover K).f b) ≫
      originalRawAmbientChartToPolynomial K =
    pullback.snd ((literalOriginalAmbientOpenCover K).f a) ((literalOriginalAmbientOpenCover K).f b) ≫
      originalRawAmbientChartToPolynomial K := by
  let a' := asOriginalRawProjectiveFrame a
  let b' := asOriginalRawProjectiveFrame b
  letI := literalOriginalRawAmbientIncl_open K a'
  letI := literalOriginalRawAmbientIncl_open K b'
  let P := literalOriginalRawAmbientPairPullback K a' b'
  let e := P.isoPullback
  change pullback.fst (literalOriginalRawAmbientIncl K a') (literalOriginalRawAmbientIncl K b') ≫
      originalRawAmbientChartToPolynomial K =
    pullback.snd (literalOriginalRawAmbientIncl K a') (literalOriginalRawAmbientIncl K b') ≫
      originalRawAmbientChartToPolynomial K
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← Category.assoc]
  change (P.isoPullback.hom ≫ _) ≫ _ = (P.isoPullback.hom ≫ _) ≫ _
  rw [P.isoPullback_hom_fst, P.isoPullback_hom_snd]
  exact (originalRawAmbientPair_over_poly K a' b').symm

def originalRawAmbientToPolynomial : literalOriginalRawAmbient K ⟶ originalRawContractionPolynomialSpec K :=
  (literalOriginalAmbientOpenCover K).glueMorphisms (fun _ => originalRawAmbientChartToPolynomial K)
    (originalRawAmbientPolynomial_compat K)

theorem originalRawAmbientToPolynomial_reads (a : OriginalPublishedFrameIndex) :
    literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) ≫ originalRawAmbientToPolynomial K =
      originalRawAmbientChartToPolynomial K :=
  (literalOriginalAmbientOpenCover K).ι_glueMorphisms _ (originalRawAmbientPolynomial_compat K) a

#print axioms originalRawAmbientPair_over_poly
#print axioms originalRawAmbientToPolynomial_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
