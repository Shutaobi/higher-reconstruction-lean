import D5ActualMeetEndModuleSheaf
import D5ActualMeetEndGenuineRestrictFace

/-! The top evaluation of the genuine End-module sheaf commutes
with restricting a section of the same T on any two nested opens.
No affine, localization or exactness hypothesis is needed here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndModuleSheafEvaluation_restriction_square
    {W V : X.Opens} (h : V ≤ W) (T : X.Modules)
    (F : End (nativeActualMeetCoefficientSheaf W T)) (x : chartSections W T) :
    nativeActualMeetInsideEndRead V V le_rfl T
      (show End (nativeActualMeetCoefficientSheaf V T) from
        (nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op F)
      (nativeActualSectionsRestriction W V h T x) =
    nativeActualSectionsRestriction W V h T (nativeActualMeetInsideEndRead W W le_rfl T F x) := by
  rw [nativeActualMeetEndModuleSheaf_restrict T h,
    nativeActualMeetEndRestrict_insideRead W V V h le_rfl T F]
  exact nativeActualMeetInsideEndRead_natural W W V le_rfl h T F x

#print axioms nativeActualMeetEndModuleSheafEvaluation_restriction_square
end HigherReconstruction.D5ActualAffine
end
