import Mathlib.CategoryTheory.MorphismProperty.Basic

/-! The actual image (including arrow isomorphisms) of a pulled-back
iso-stable property is the original property for an object-surjective,
Hom-surjective functor. Work with abstract categories here so that this
calculation does not unfold any native graded Hom implementation. -/
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {C D : Type*} [Category C] [Category D]

theorem originalMorphismProperty_map_inverseImage_of_onto31
    (J : C ⥤ D) (V : MorphismProperty D) [V.RespectsIso]
    (hObj : Function.Surjective J.obj)
    (hMap : ∀ A B : C, Function.Surjective
      (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B))) :
    (V.inverseImage J).map J = V := by
  apply le_antisymm
  · exact (MorphismProperty.map_le_iff (V.inverseImage J) (F:=J) V).mpr le_rfl
  · intro X Y f hf
    obtain ⟨A,rfl⟩ := hObj X
    obtain ⟨B,rfl⟩ := hObj Y
    obtain ⟨g,rfl⟩ := hMap A B f
    exact (V.inverseImage J).map_mem_map J g hf

#print axioms originalMorphismProperty_map_inverseImage_of_onto31
end HigherReconstruction.PointRecovery.Morita
