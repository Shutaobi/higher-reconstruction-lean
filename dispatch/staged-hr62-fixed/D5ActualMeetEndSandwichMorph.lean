import D5ActualMeetEndSandwichRestriction

/-! The fixed two-sided action on actual local End coefficients is
a sheaf morphism on the very same End. The naturality proof uses
the original thin restriction, and the scalar proof is local. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualMeetEndSandwichMorph (a b : End T) :
    nativeActualMeetEndModuleSheaf T ⟶ nativeActualMeetEndModuleSheaf T := by
  let E := nativeActualMeetEndModuleSheaf T
  let F := E.val.presheaf
  let η : F ⟶ F :=
    { app := fun V => AddCommGrpCat.ofHom
        (nativeActualMeetEndSandwichLinear V.unop a b).toAddMonoidHom
      naturality := by
        intro V W f
        apply ConcreteCategory.hom_ext
        intro z
        let h : W.unop ≤ V.unop := leOfHom f.unop
        have hf : f = (homOfLE h).op := Subsingleton.elim _ _
        rw [hf]
        exact (nativeActualMeetEndSandwichLinear_restrict a b h z).symm }
  refine ⟨PresheafOfModules.homMk η ?_⟩
  intro V r z
  exact map_smul (nativeActualMeetEndSandwichLinear V.unop a b) r z

theorem nativeActualMeetEndSandwichMorph_sections (a b : End T) (W : X.Opens)
    (z : chartSections W (nativeActualMeetEndModuleSheaf T)) :
    (nativeActualMeetEndSandwichMorph a b).val.app (op W) z =
      nativeActualMeetEndSandwichLinear W a b z :=
  rfl

#print axioms nativeActualMeetEndSandwichMorph
#print axioms nativeActualMeetEndSandwichMorph_sections
end HigherReconstruction.D5ActualAffine
end
