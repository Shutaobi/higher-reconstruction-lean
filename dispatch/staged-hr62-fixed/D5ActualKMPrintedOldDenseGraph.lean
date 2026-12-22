import D5ActualKMPrintedOldPuOriginalAmbient
import D5ActualIndependentOldPuDense
import HROriginalKMIndependentOldRawWireOverPolynomial

/-! The printed five-coordinate Pu map reads the fixed, original
common dense graph used in the closure universal property. Its
projective ambient map stays over the original Wire scalar; it
is not a second independent dense chart. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalFirstRefinement
open HROriginalKMRawWholeDenseAgreement HROriginalKMIndependentOldRawAtlas
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMOriginalRawAmbientGlobalPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalKMPrintedOldDenseGraph_same_ambient :
    oldVDenseUToPu K ≫ originalKMPrintedPuToOriginalAmbient K =
      independentOldRawDense K ≫ independentOldRawInAmbient K := by
  rw [originalKMPrintedPuToOriginalAmbient_eq, ← Category.assoc, independentOldRawDense_factors_none]

theorem originalKMPrintedPuToOriginalAmbient_over_originalWire :
    originalKMPrintedPuToOriginalAmbient K ≫ originalRawAmbientToPolynomial K =
      independentOldWireSixIncl K none ≫ independentOldRawWireProjection K ≫
        originalWireSurfaceToPolynomial K := by
  rw [originalKMPrintedPuToOriginalAmbient_eq, Category.assoc,
    ← independentOldRawWireProjection_over_polynomial]

#print axioms originalKMPrintedOldDenseGraph_same_ambient
#print axioms originalKMPrintedPuToOriginalAmbient_over_originalWire

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
