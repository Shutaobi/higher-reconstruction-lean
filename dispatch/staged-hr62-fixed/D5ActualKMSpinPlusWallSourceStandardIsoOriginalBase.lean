import D5ActualKMSpinPlusWallSourceStandardIsoRead
import D5ActualKMSpinPlusWallStandardLegsSameOriginalBase

/-! The exact source isomorphism preserves the given WallBase. This is
read on the two specific glued source charts, after comparing their
actual standard legs with the already accepted source scalar. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (K : Type u) [Field K]

theorem actualKMSpinPlusWallSourceStandardIso_overOriginalBase :
    (actualKMSpinPlusWallSourceStandardIso K).hom ≫
      nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K) =
        actualKMSpinPlusWallSourceToBase K := by
  let f := actualKMSpinPlusWallSourceLeft K
  let g := actualKMSpinPlusWallSourceRight K
  let e := actualKMSpinPlusWallSourceStandardIso K
  let q := nativeOrdinaryReciprocalLineToBase (ActualKMSpinPlusWallBase K)
  apply (actualKMSpinPlusWallSourceSchemeCover K).hom_ext
  intro b
  change includeChart f g b ≫ (e.hom ≫ q) =
    includeChart f g b ≫ actualKMSpinPlusWallSourceToBase K
  calc
    _ = (includeChart f g b ≫ e.hom) ≫ q := (Category.assoc _ _ _).symm
    _ = actualTwoOpenLeg (actualKMSpinPlusWallStandardLeft K) (actualKMSpinPlusWallStandardRight K) b ≫ q :=
      congrArg (fun a => a ≫ q) (actualKMSpinPlusWallSourceStandardIso_read K b)
    _ = _ := by
      cases b
      · exact (actualKMSpinPlusWallStandardLegs_same_original_base K).1
      · exact (actualKMSpinPlusWallStandardLegs_same_original_base K).2

#print axioms actualKMSpinPlusWallSourceStandardIso_overOriginalBase
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
