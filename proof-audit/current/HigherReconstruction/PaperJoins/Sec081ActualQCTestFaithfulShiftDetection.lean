import HigherReconstruction.D5GeoGenerator
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-! Detection on an actual object of a restricted derived category transfers
to its specified ambient image. Only that object, its ambient shift reads and
its zero-object implication are used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
set_option autoImplicit false

theorem actualQCDetectsViaFaithfulShiftAt81
    {D E : Type*} [Category D] [Category E]
    (ι : D ⥤ E) [ι.Faithful]
    (S : ℤ → D ⥤ D) (S' : ℤ → E ⥤ E)
    (U Z : D) (U' Z' : E)
    (eU : ι.obj U ≅ U')
    (read : ∀ n, ι.obj ((S n).obj Z) ≅ (S' n).obj Z')
    (gen : Detects S U)
    (zero : IsZero Z → IsZero Z')
    (h : ∀ n : ℤ, Subsingleton (U' ⟶ (S' n).obj Z')) :
    IsZero Z' := by
  apply zero
  apply gen Z
  intro n
  letI := h n
  refine ⟨fun f g => ?_⟩
  apply ι.map_injective
  have eq : eU.inv ≫ ι.map f ≫ (read n).hom = eU.inv ≫ ι.map g ≫ (read n).hom :=
    Subsingleton.elim _ _
  have eq' := (cancel_epi eU.inv).1 eq
  exact (cancel_mono (read n).hom).1 eq'

#print axioms actualQCDetectsViaFaithfulShiftAt81
end HigherReconstruction.D5ActualAffine
end
