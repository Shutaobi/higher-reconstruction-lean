import D5ActualKMSpinPlusWallOpenGluingToOriginal
import D5ActualKMSpinPlusWallNativeHalvesAgreeOriginal32

/-! Both charts of the actual glued spin-plus line map to the
independently glued original 32-chart closure via its checked comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualKMSpinPlusWallOpenGluingToIndependentOldRaw_agree :
    actualKMSpinPlusWallSourceLeft K ≫ actualKMSpinPlusWallUHalfToOriginal32 K =
      actualKMSpinPlusWallSourceRight K ≫ actualKMSpinPlusWallVHalfToOriginal32 K :=
  actualKMSpinPlusWallNativeHalvesToOriginal32_agree K

def actualKMSpinPlusWallOpenGluingToIndependentOldRaw :
    ActualKMSpinPlusWallOpenGluing K ⟶ independentOldRawScheme K :=
  descend (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
    (actualKMSpinPlusWallUHalfToOriginal32 K) (actualKMSpinPlusWallVHalfToOriginal32 K)
    (actualKMSpinPlusWallOpenGluingToIndependentOldRaw_agree K)

theorem actualKMSpinPlusWallOpenGluingToIndependentOldRaw_left :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) false ≫
      actualKMSpinPlusWallOpenGluingToIndependentOldRaw K =
      actualKMSpinPlusWallUHalfToOriginal32 K :=
  descend_left _ _ _ _ _

theorem actualKMSpinPlusWallOpenGluingToIndependentOldRaw_right :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) true ≫
      actualKMSpinPlusWallOpenGluingToIndependentOldRaw K =
      actualKMSpinPlusWallVHalfToOriginal32 K :=
  descend_right _ _ _ _ _

#print axioms actualKMSpinPlusWallOpenGluingToIndependentOldRaw_left
#print axioms actualKMSpinPlusWallOpenGluingToIndependentOldRaw_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
