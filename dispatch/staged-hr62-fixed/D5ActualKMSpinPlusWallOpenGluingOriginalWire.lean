import D5ActualKMSpinPlusWallOpenGluingToIndependentOldRaw
import D5ActualKMSpinPlusWallSourceBase
import D5ActualKMSpinPlusWallWireAffineContractions

/-! The direct two-open wall map to the independent original closure
contracts globally to the very same original marked Wire point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMNamedSixFaithfulTarget HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallOpenGluingToIndependentOldRaw_wire :
    actualKMSpinPlusWallOpenGluingToIndependentOldRaw K ≫ independentOldRawWireProjection K =
      actualKMSpinPlusWallSourceToBase K ≫ actualKMSpinPlusWallPointToWire K := by
  let f := actualKMSpinPlusWallSourceLeft K
  let g := actualKMSpinPlusWallSourceRight K
  apply (actualKMSpinPlusWallSourceSchemeCover K).hom_ext
  intro b
  cases b
  · change includeChart f g false ≫
        (actualKMSpinPlusWallOpenGluingToIndependentOldRaw K ≫ independentOldRawWireProjection K) =
      includeChart f g false ≫ (actualKMSpinPlusWallSourceToBase K ≫ actualKMSpinPlusWallPointToWire K)
    calc
      _ = actualKMSpinPlusWallUHalfToOriginal32 K ≫ independentOldRawWireProjection K := by
        rw [← Category.assoc, actualKMSpinPlusWallOpenGluingToIndependentOldRaw_left]
      _ = actualKMSpinPlusWallUHalfToOriginal K ≫ originalSixWireProjection K := by
        simpa only [actualKMSpinPlusWallUHalfToOriginal, Category.assoc] using
          actualKMSpinPlusWallUHalfToOriginal32_wire K
      _ = exactSpecMap (actualKMSpinPlusWallUConstantMap K) ≫ actualKMSpinPlusWallPointToWire K :=
        actualKMSpinPlusWallUHalf_wire K
      _ = _ := by rw [← Category.assoc, actualKMSpinPlusWallSourceToBase_left]
  · change includeChart f g true ≫
        (actualKMSpinPlusWallOpenGluingToIndependentOldRaw K ≫ independentOldRawWireProjection K) =
      includeChart f g true ≫ (actualKMSpinPlusWallSourceToBase K ≫ actualKMSpinPlusWallPointToWire K)
    calc
      _ = actualKMSpinPlusWallVHalfToOriginal32 K ≫ independentOldRawWireProjection K := by
        rw [← Category.assoc, actualKMSpinPlusWallOpenGluingToIndependentOldRaw_right]
      _ = actualKMSpinPlusWallVHalfToOriginal K ≫ originalSixWireProjection K := by
        simpa only [actualKMSpinPlusWallVHalfToOriginal, Category.assoc] using
          actualKMSpinPlusWallVHalfToOriginal32_wire K
      _ = exactSpecMap (Polynomial.C : ActualKMSpinPlusWallBase K →+* Polynomial (ActualKMSpinPlusWallBase K)) ≫
          actualKMSpinPlusWallPointToWire K :=
        actualKMSpinPlusWallVHalf_wire K
      _ = _ := by rw [← Category.assoc, actualKMSpinPlusWallSourceToBase_right]

#print axioms actualKMSpinPlusWallOpenGluingToIndependentOldRaw_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
