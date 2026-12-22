import D5ActualKMSpinPlusWallStandardCover
import D5ActualTwoOpenLiteralGluingIso

/-! Only construct the source iso from the actual cover and overlap. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallSourceStandardIso :
    ActualKMSpinPlusWallOpenGluing K ≅ ActualKMSpinPlusWallStandardLine K :=
  @actualTwoOpenGluingIso (ActualKMSpinPlusMixedHalf K) (ActualKMSpinPlusUHalf K) (ActualKMSpinPlusVHalf K)
    (ActualKMSpinPlusWallStandardLine K)
    (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
    (actualKMSpinPlusWallSourceLeft_open K) (actualKMSpinPlusWallSourceRight_open K)
    (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K)
    (actualKMSpinPlusWallStandardLeft_open K) (actualKMSpinPlusWallStandardRight_open K)
    (actualKMSpinPlusWallStandard_covers K) (actualKMSpinPlusWallStandard_exactIntersection K)

#print axioms actualKMSpinPlusWallSourceStandardIso
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
