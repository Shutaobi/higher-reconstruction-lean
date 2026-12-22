import D5ActualKMSpinPlusWallSourceStandardIsoRead

/-! Transport the exact two legs to the same original native graph. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]
open HROriginalSecondSixthGlue
variable [CharZero K]

def actualKMSpinPlusWallStandardToOriginal :
    ActualKMSpinPlusWallStandardLine K ⟶ literalSixChartScheme K :=
  (actualKMSpinPlusWallSourceStandardIso K).inv ≫ actualKMSpinPlusWallOpenGluingToOriginal K

private theorem transportLeg {A C D Z : Scheme.{u}} (e : C ≅ D)
    (l : A ⟶ C) (r : A ⟶ D) (g : C ⟶ Z) (h : l ≫ e.hom = r) :
    r ≫ (e.inv ≫ g) = l ≫ g := by
  calc
    _ = (l ≫ e.hom) ≫ (e.inv ≫ g) := congrArg (fun q => q ≫ (e.inv ≫ g)) h.symm
    _ = l ≫ (e.hom ≫ e.inv ≫ g) := Category.assoc _ _ _
    _ = _ := congrArg (fun q => l ≫ q) (Iso.hom_inv_id_assoc e g)

theorem actualKMSpinPlusWallStandardToOriginal_left :
    actualKMSpinPlusWallStandardLeft K ≫ actualKMSpinPlusWallStandardToOriginal K =
      actualKMSpinPlusWallUHalfToOriginal K :=
  (transportLeg (actualKMSpinPlusWallSourceStandardIso K)
    (includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) false)
    (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallOpenGluingToOriginal K)
    (actualKMSpinPlusWallSourceStandardIso_read K false)).trans
      (actualKMSpinPlusWallOpenGluingToOriginal_left K)

theorem actualKMSpinPlusWallStandardToOriginal_right :
    actualKMSpinPlusWallStandardRight K ≫ actualKMSpinPlusWallStandardToOriginal K =
      actualKMSpinPlusWallVHalfToOriginal K :=
  (transportLeg (actualKMSpinPlusWallSourceStandardIso K)
    (includeChart (actualKMSpinPlusWallSourceLeft K) (actualKMSpinPlusWallSourceRight K) true)
    (actualKMSpinPlusWallStandardRight K) (actualKMSpinPlusWallOpenGluingToOriginal K)
    (actualKMSpinPlusWallSourceStandardIso_read K true)).trans
      (actualKMSpinPlusWallOpenGluingToOriginal_right K)

#print axioms actualKMSpinPlusWallStandardToOriginal_left
#print axioms actualKMSpinPlusWallStandardToOriginal_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
