import HigherReconstruction.DiagonalBRTVInverseCokerMarkedEnd21

/-! Read the given inverse-Coker component while its source and target
functors are still typed variables, before substituting the original
large diagram. This is the same component, not a choice of comparison. -/
namespace HigherReconstruction.PointRecovery.Morita
open _root_.CategoryTheory
universe u v w z
variable {C : Type u} {D : Type v}
variable [_root_.CategoryTheory.Category.{w} C] [_root_.CategoryTheory.Category.{z} D]
variable (S : C ⥤ D) (G : D ⥤ C) (eta : S ⋙ G ≅ 𝟭 C)
variable {X : C} {Y : D}

def inverseCokerMarkedComponent21 (X : C) : G.obj (S.obj X) ⟶ X :=
  (eta.app X).hom

theorem inverseCokerMarkedIso_arrow_component21 (a : S.obj X ≅ Y)
    (f : S.obj X ⟶ Y) (hf : a.hom = f) :
    G.map f ≫ (inverseCokerMarkedIso21 S G eta a).hom =
      inverseCokerMarkedComponent21 S G eta X :=
  inverseCokerMarkedIso_arrow21 S G eta a f hf

#print axioms inverseCokerMarkedComponent21
#print axioms inverseCokerMarkedIso_arrow_component21
end HigherReconstruction.PointRecovery.Morita
