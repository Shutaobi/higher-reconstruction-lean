import D5ActualKMSpinPlusWallStandardCover
import D5ActualTwoOpenLiteralGluingIso

/-! The actual fifth-wall two-open gluing has the genuine ordinary
reciprocal relative line as its source, retaining the actual two legs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallSourceStandardIso :
    ActualKMSpinPlusWallOpenGluing K ≅ ActualKMSpinPlusWallStandardLine K :=
  actualTwoOpenGluingIso (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K)
    (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K)
    (actualKMSpinPlusWallStandard_covers K) (actualKMSpinPlusWallStandard_exactIntersection K)

theorem actualKMSpinPlusWallSourceStandardIso_read (b : Bool) :
    includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) b ≫
      (actualKMSpinPlusWallSourceStandardIso K).hom =
      actualTwoOpenLeg (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K) b :=
  actualTwoOpenGluingIso_read _ _ _ _ _ _ b

variable [CharZero K]

def actualKMSpinPlusWallStandardToOriginal :
    ActualKMSpinPlusWallStandardLine K ⟶ literalSixChartScheme K :=
  (actualKMSpinPlusWallSourceStandardIso K).inv ≫ actualKMSpinPlusWallOpenGluingToOriginal K

theorem actualKMSpinPlusWallStandardToOriginal_left :
    actualKMSpinPlusWallStandardLeft K ≫ actualKMSpinPlusWallStandardToOriginal K =
      actualKMSpinPlusWallUHalfToOriginal K := by
  have h : includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) false ≫
      (actualKMSpinPlusWallSourceStandardIso K).hom = actualKMSpinPlusWallStandardLeft K :=
    actualKMSpinPlusWallSourceStandardIso_read K false
  rw [← h, Category.assoc, actualKMSpinPlusWallStandardToOriginal, Iso.hom_inv_id_assoc,
    actualKMSpinPlusWallOpenGluingToOriginal_left]

theorem actualKMSpinPlusWallStandardToOriginal_right :
    actualKMSpinPlusWallStandardRight K ≫ actualKMSpinPlusWallStandardToOriginal K =
      actualKMSpinPlusWallVHalfToOriginal K := by
  have h : includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) true ≫
      (actualKMSpinPlusWallSourceStandardIso K).hom = actualKMSpinPlusWallStandardRight K :=
    actualKMSpinPlusWallSourceStandardIso_read K true
  rw [← h, Category.assoc, actualKMSpinPlusWallStandardToOriginal, Iso.hom_inv_id_assoc,
    actualKMSpinPlusWallOpenGluingToOriginal_right]

#print axioms actualKMSpinPlusWallSourceStandardIso_read
#print axioms actualKMSpinPlusWallStandardToOriginal_left
#print axioms actualKMSpinPlusWallStandardToOriginal_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
