import HROriginalKMOriginalRawAmbientOverPolynomial
import HROriginalKMOriginalRawAmbientGlue
import HROriginalKMOriginalRawAmbientPairAlignment
import HROriginalKMPullbackProjectionCompat

/-! The two independently chosen original projective ambient legs
on each actual pullback read the identical lower polynomial base. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientPairAlignment HROriginalKMOriginalRawAmbientGlue
open HROriginalKMPullbackProjectionCompat
universe u
variable (K : Type u) [Field K]

theorem originalRawAmbientPair_over_poly (a b : RawOriginalProjectiveFrame) :
    originalRawAmbientPairSwitch K a b ≫ originalRawAmbientPairIncl K b a ≫ originalRawAmbientChartToPolynomial K =
      originalRawAmbientPairIncl K a b ≫ originalRawAmbientChartToPolynomial K := by
  rw [← Category.assoc, originalRawAmbientPair_right_read, Category.assoc]
  exact originalRawAmbientExactSwitch_over_poly K a b
    (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1

attribute [local instance] literalOriginalRawAmbientIncl_open

theorem originalRawAmbientPair_projections_poly (a b : RawOriginalProjectiveFrame) :
    pullback.fst (literalOriginalRawAmbientIncl K a) (literalOriginalRawAmbientIncl K b) ≫
      originalRawAmbientChartToPolynomial K =
    pullback.snd (literalOriginalRawAmbientIncl K a) (literalOriginalRawAmbientIncl K b) ≫
      originalRawAmbientChartToPolynomial K :=
  pullback_projections_compatible (literalOriginalRawAmbientPairPullback K a b)
    (originalRawAmbientPair_over_poly K a b).symm

#print axioms originalRawAmbientPair_over_poly
#print axioms originalRawAmbientPair_projections_poly
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
