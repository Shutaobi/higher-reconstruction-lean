import D5ActualKMSpinPlusWallOriginal32FirstRatioCommon
import D5ActualOriginalCanonicalVRawFactor
import HROriginalKMMarkedP1FactorRead

/-! The actual V₂ half reads the exact first raw slot in its original
standard chart, after the same wall polynomial map and the same
independent 32-frame projection. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMMarkedP1 HROriginalRawFiveGenerators
open HROriginalKMCompletedAffineOverIndependentOld HROriginalKMIndependentOldRawAtlas
open HROriginalRawAmbientFiveFactor
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallVHalfToOriginal32_first_affine :
    actualKMSpinPlusWallVHalfToOriginal32 K ≫ actualKMSpinPlusOriginal32FirstRatio K =
      lineTestChart ((actualKMSpinPlusWallPivotRead K).comp (actualCanonicalVRawPivotCoefficients K 2))
        (actualKMSpinPlusWallPivotRead K (actualCanonicalVRawPivotSlot K 2 (none : Option (Fin 4)))) ≫
          lineInclude (HROriginalWireBase.Raw K) (actualCanonicalVRawPivotMark (2 : Fin 5) none) := by
  have h : actualKMSpinPlusWallVHalfToOriginal32 K =
      exactSpecMap (actualKMSpinPlusWallPivotRead K) ≫ originalSixChartIntoIndependentOld K (some (2 : Fin 5)) :=
    rfl
  rw [h,actualKMSpinPlusOriginal32FirstRatio]
  simp only [Category.assoc,actualCanonicalVRawPivot_originalLine,lineTestFactor_natural]

#print axioms actualKMSpinPlusWallVHalfToOriginal32_first_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
