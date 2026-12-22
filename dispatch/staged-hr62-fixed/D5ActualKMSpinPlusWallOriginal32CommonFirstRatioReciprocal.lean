import D5ActualKMSpinPlusWallOriginal32VFirstAffineRead
import D5ActualKMSpinPlusWallOriginalHalvesFirstRatio

/-! On the literal mixed overlap, the common first marked ratio in
the independent original 32 closure is the actual V coordinate,
hence precisely the reciprocal of the actual U coordinate. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMMarkedP1 HROriginalRawFiveGenerators
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallVHalfToOriginal32_first_coordinate :
    actualKMSpinPlusWallPivotRead K (actualCanonicalVRawPivotSlot K 2 (none : Option (Fin 4))) =
      Polynomial.X :=
  (congrArg (actualKMSpinPlusWallPivotRead K) (actualCanonicalVRawPivotRead_first K 2)).trans
    (actualKMSpinPlusWallOriginalVHalfFirstRatio K)

theorem actualKMSpinPlusWallVHalfToOriginal32_first_standard_variable :
    actualKMSpinPlusWallVHalfToOriginal32 K ≫ actualKMSpinPlusOriginal32FirstRatio K =
      lineTestChart ((actualKMSpinPlusWallPivotRead K).comp (actualCanonicalVRawPivotCoefficients K 2))
        Polynomial.X ≫
      lineInclude (HROriginalWireBase.Raw K) (actualCanonicalVRawPivotMark (2 : Fin 5) none) := by
  rw [actualKMSpinPlusWallVHalfToOriginal32_first_affine,
      actualKMSpinPlusWallVHalfToOriginal32_first_coordinate]

theorem actualKMSpinPlusWallOriginal32CommonFirstRatio_reads_reciprocal :
    exactSpecMap (actualKMSpinPlusWallUOpenToMixed K) ≫
      (actualKMSpinPlusWallUHalfToOriginal32 K ≫ actualKMSpinPlusOriginal32FirstRatio K) =
        lineTestChart ((actualKMSpinPlusWallVLineToMixed K).comp
          ((actualKMSpinPlusWallPivotRead K).comp (actualCanonicalVRawPivotCoefficients K 2)))
          (actualKMSpinPlusWallUMixedInvU K) ≫
        lineInclude (HROriginalWireBase.Raw K) (actualCanonicalVRawPivotMark (2 : Fin 5) none) := by
  rw [actualKMSpinPlusWallOriginal32FirstRatio_common,actualKMSpinPlusWallVHalfToOriginal32_first_standard_variable]
  simpa only [actualKMSpinPlusWallVLineToMixed_X] using lineTestFactor_natural
    (actualKMSpinPlusWallVLineToMixed K)
    ((actualKMSpinPlusWallPivotRead K).comp (actualCanonicalVRawPivotCoefficients K 2))
    Polynomial.X (actualCanonicalVRawPivotMark (2 : Fin 5) none)

#print axioms actualKMSpinPlusWallVHalfToOriginal32_first_coordinate
#print axioms actualKMSpinPlusWallVHalfToOriginal32_first_standard_variable
#print axioms actualKMSpinPlusWallOriginal32CommonFirstRatio_reads_reciprocal
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
