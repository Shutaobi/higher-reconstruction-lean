import D5ActualKMChainSimpleWallRawFactorAffine

/-! Identify the actual original jth projective factor on the entire
glued relative wall P¹ by its two literal native affine legs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

theorem actualKMChainSimpleWallLineToOriginal_reads_factor :
    actualKMChainSimpleWallLineToOriginal K j ≫ actualKMChainSimpleWallRawFactor K j =
      lineStandardBaseChangeMap (actualKMChainSimpleWallRawPointRead K j) := by
  apply nativeMarkedP1_hom_ext (ActualKMChainSimpleWallBase K j)
  intro b
  cases b
  · simpa only [← Category.assoc, actualKMChainSimpleWallLineToOriginal_left, actualKMChainWallLineLeftMap] using
      actualKMChainSimpleWallRawFactor_affine K j false
  · simpa only [← Category.assoc, actualKMChainSimpleWallLineToOriginal_right, actualKMChainWallLineRightMap] using
      actualKMChainSimpleWallRawFactor_affine K j true

#print axioms actualKMChainSimpleWallLineToOriginal_reads_factor
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
