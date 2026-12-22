import D5ActualKMChainSimpleWallSchemeLegs

/-! Four literal relative P¹ maps over the four adjacent simple-root
walls. They land in the original six-chart scheme by the genuine
pre-residue pair pullback, not just by agreement on field points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondToFirst HROriginalSecondSixthGlue HROriginalSecondSixPairPullbacks
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

private theorem actualKMChainSimpleWallLine_agrees :
    lineLeft (ActualKMChainSimpleWallBase K j) ≫
      (actualKMChainWallLineLeftMap K j ≫ literalSixChartIncl K (some j.castSucc)) =
    lineRight (ActualKMChainSimpleWallBase K j) ≫
      (actualKMChainWallLineRightMap K j ≫ literalSixChartIncl K (some j.succ)) := by
  rw [← Category.assoc, ← Category.assoc, ← actualKMChainWallLineCommonMap_fst, ← actualKMChainWallLineCommonMap_snd,
    Category.assoc, Category.assoc, (literalSixPairPullback K (some j.castSucc) (some j.succ)).w]

def actualKMChainSimpleWallLineToOriginal :
    markedP1 (ActualKMChainSimpleWallBase K j) ⟶ literalSixChartScheme K :=
  descend (lineLeft (ActualKMChainSimpleWallBase K j)) (lineRight (ActualKMChainSimpleWallBase K j))
    (actualKMChainWallLineLeftMap K j ≫ literalSixChartIncl K (some j.castSucc))
    (actualKMChainWallLineRightMap K j ≫ literalSixChartIncl K (some j.succ))
    (actualKMChainSimpleWallLine_agrees K j)

theorem actualKMChainSimpleWallLineToOriginal_left :
    lineInclude (ActualKMChainSimpleWallBase K j) false ≫ actualKMChainSimpleWallLineToOriginal K j =
      actualKMChainWallLineLeftMap K j ≫ literalSixChartIncl K (some j.castSucc) :=
  descend_left _ _ _ _ _

theorem actualKMChainSimpleWallLineToOriginal_right :
    lineInclude (ActualKMChainSimpleWallBase K j) true ≫ actualKMChainSimpleWallLineToOriginal K j =
      actualKMChainWallLineRightMap K j ≫ literalSixChartIncl K (some j.succ) :=
  descend_right _ _ _ _ _

#print axioms actualKMChainSimpleWallLineToOriginal_left
#print axioms actualKMChainSimpleWallLineToOriginal_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
