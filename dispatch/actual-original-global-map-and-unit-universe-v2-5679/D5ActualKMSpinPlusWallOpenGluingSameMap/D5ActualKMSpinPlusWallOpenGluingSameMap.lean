import D5ActualKMSpinPlusWallOpenGluingToIndependentOldRaw

/-! The directly descended wall line and the native descent followed
by the original comparison are the same map on the literal two-open source. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem actualKMSpinPlusWallOpenGluingToIndependentOldRaw_via_native :
    actualKMSpinPlusWallOpenGluingToIndependentOldRaw K =
      actualKMSpinPlusWallOpenGluingToOriginal K ≫ (nativeToIndependentOldRawIso K).hom := by
  let f := actualKMSpinPlusWallSourceLeft K
  let g := actualKMSpinPlusWallSourceRight K
  let C : Scheme.OpenCover.{0} (ActualKMSpinPlusWallOpenGluing K) :=
    Scheme.Cover.mkOfCovers Bool (side (ActualKMSpinPlusUHalf K) (ActualKMSpinPlusVHalf K))
      (includeChart f g) (charts_cover f g) (includeChart_open f g)
  apply C.hom_ext
  intro b
  cases b
  · change includeChart f g false ≫ actualKMSpinPlusWallOpenGluingToIndependentOldRaw K =
      includeChart f g false ≫
        (actualKMSpinPlusWallOpenGluingToOriginal K ≫ (nativeToIndependentOldRawIso K).hom)
    calc
      _ = actualKMSpinPlusWallUHalfToOriginal32 K := actualKMSpinPlusWallOpenGluingToIndependentOldRaw_left K
      _ = actualKMSpinPlusWallUHalfToOriginal K ≫ (nativeToIndependentOldRawIso K).hom :=
        (Category.assoc _ _ _).symm
      _ = _ := by rw [← Category.assoc, actualKMSpinPlusWallOpenGluingToOriginal_left]
  · change includeChart f g true ≫ actualKMSpinPlusWallOpenGluingToIndependentOldRaw K =
      includeChart f g true ≫
        (actualKMSpinPlusWallOpenGluingToOriginal K ≫ (nativeToIndependentOldRawIso K).hom)
    calc
      _ = actualKMSpinPlusWallVHalfToOriginal32 K := actualKMSpinPlusWallOpenGluingToIndependentOldRaw_right K
      _ = actualKMSpinPlusWallVHalfToOriginal K ≫ (nativeToIndependentOldRawIso K).hom :=
        (Category.assoc _ _ _).symm
      _ = _ := by rw [← Category.assoc, actualKMSpinPlusWallOpenGluingToOriginal_right]

#print axioms actualKMSpinPlusWallOpenGluingToIndependentOldRaw_via_native
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
