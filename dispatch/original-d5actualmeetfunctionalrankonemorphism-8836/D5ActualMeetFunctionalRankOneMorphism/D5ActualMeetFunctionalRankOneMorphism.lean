import D5ActualEndSheafFunctionalRankOneRestriction
import D5ActualMeetFunctionalRankOneAdditivity
import D5ActualMeetFunctionalRankOneScalar

/-! The rank-one operation against one genuine functional is a map
from the given module sheaf T into its actual End sheaf. Its section
read is the previously checked rank-one end, on the original open. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualFunctionalRankOneNat (p : T ⟶ nativeStructureModule X) :
    T.val.presheaf ⟶ (nativeActualMeetEndModuleSheaf T).val.presheaf where
  app V := AddCommGrpCat.ofHom (nativeActualMeetFunctionalRankOneAddHom V.unop p)
  naturality := by
    intro V W f
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    let h : W.unop ≤ V.unop := leOfHom f.unop
    let g : V ⟶ W := (homOfLE h).op
    have hg : g = f := Subsingleton.elim _ _
    change nativeActualMeetFunctionalRankOne W.unop p (T.val.presheaf.map f x) =
      (nativeActualMeetEndModuleSheaf T).val.presheaf.map f
        (nativeActualMeetFunctionalRankOne V.unop p x)
    rw [← hg]
    exact (nativeActualEndSheafFunctionalRankOne_restrict V.unop W.unop h p x).symm

def nativeActualFunctionalRankOneMorphism (p : T ⟶ nativeStructureModule X) :
    T ⟶ nativeActualMeetEndModuleSheaf T := by
  refine ⟨PresheafOfModules.homMk (nativeActualFunctionalRankOneNat p) ?_⟩
  intro V r x
  exact nativeActualMeetFunctionalRankOne_smul V.unop p r x

theorem nativeActualFunctionalRankOneMorphism_sections (W : X.Opens)
    (p : T ⟶ nativeStructureModule X) (x : chartSections W T) :
    ((nativeActualFunctionalRankOneMorphism p).val.app (op W) x :
        End (nativeActualMeetCoefficientSheaf W T)) =
      nativeActualMeetFunctionalRankOne W p x := rfl

#print axioms nativeActualFunctionalRankOneNat
#print axioms nativeActualFunctionalRankOneMorphism
#print axioms nativeActualFunctionalRankOneMorphism_sections
end HigherReconstruction.D5ActualAffine
end
