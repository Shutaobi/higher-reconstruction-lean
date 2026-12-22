import D5ActualKMSpinPlusWallSourceStandardIso

/-! The two legs of the same source iso, with the actual proof inputs fixed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallSourceStandardIso_read (b : Bool) :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) b ≫
      (actualKMSpinPlusWallSourceStandardIso K).hom =
      actualTwoOpenLeg (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K) b :=
  @actualTwoOpenGluingIso_read (ActualKMSpinPlusMixedHalf K) (ActualKMSpinPlusUHalf K) (ActualKMSpinPlusVHalf K)
    (ActualKMSpinPlusWallStandardLine K)
    (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
    (actualKMSpinPlusWallSourceLeft_open K) (actualKMSpinPlusWallSourceRight_open K)
    (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K)
    (actualKMSpinPlusWallStandardLeft_open K) (actualKMSpinPlusWallStandardRight_open K)
    (actualKMSpinPlusWallStandard_covers K) (actualKMSpinPlusWallStandard_exactIntersection K) b

#print axioms actualKMSpinPlusWallSourceStandardIso_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
