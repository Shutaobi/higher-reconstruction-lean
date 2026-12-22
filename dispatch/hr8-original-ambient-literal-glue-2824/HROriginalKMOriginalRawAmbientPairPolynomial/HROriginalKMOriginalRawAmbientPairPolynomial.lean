import HROriginalKMOriginalRawAmbientOverPolynomial
import HROriginalKMOriginalRawAmbientPairAlignment

/-! The actual two original projective ambient overlap legs read
the same lower polynomial contraction base. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawAmbientDescriptors HROriginalKMOriginalRawAmbientCycle
open HROriginalKMOriginalRawAmbientPairAlignment
universe u
variable (K : Type u) [Field K]

theorem originalRawAmbientPair_over_poly (a b : RawOriginalProjectiveFrame) :
    originalRawAmbientPairSwitch K a b ≫ originalRawAmbientPairIncl K b a ≫ originalRawAmbientChartToPolynomial K =
      originalRawAmbientPairIncl K a b ≫ originalRawAmbientChartToPolynomial K := by
  rw [← Category.assoc, originalRawAmbientPair_right_read, Category.assoc]
  exact originalRawAmbientExactSwitch_over_poly K a b
    (originalRawAmbientPairDescriptor a b).2 (originalRawAmbientPairDescriptor a b).1

#print axioms originalRawAmbientPair_over_poly
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
