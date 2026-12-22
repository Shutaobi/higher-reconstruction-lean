import D5ActualMeetEndModuleSheafEvaluationNaturality
import D5ActualSectionsEndQCLocalization

/-! The actual E restriction is the unique localized end of the
same section endomorphism. In contrast to the global-T read, F is a
section of E on W, with no assumed extension to all of X. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndModuleSheafEvaluation_localized_restriction
    {W V : X.Opens} (h : V ≤ W) (T : X.Modules) (S : Submonoid (X.presheaf.obj (op W)))
    (ringLoc : NativeActualRingLocalizes W V h S) (modLoc : NativeActualModuleLocalizes W V h T S)
    (r : NativeActualEndLocalization W V h T S)
    (F : End (nativeActualMeetCoefficientSheaf W T)) :
    r.map (nativeActualMeetInsideEndRead W W le_rfl T F) =
      nativeActualMeetInsideEndRead V V le_rfl T
        (show End (nativeActualMeetCoefficientSheaf V T) from
          (nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op F) := by
  let f := nativeActualMeetInsideEndRead W W le_rfl T F
  obtain ⟨_, _, unique⟩ :=
    nativeActualSectionEnd_existsUnique_on_localizedOpen W V h T S ringLoc modLoc f
  exact (unique _ (r.reads f)).trans
    ((unique _ (nativeActualMeetEndModuleSheafEvaluation_restriction_square h T F)).symm)

#print axioms nativeActualMeetEndModuleSheafEvaluation_localized_restriction
end HigherReconstruction.D5ActualAffine
end
