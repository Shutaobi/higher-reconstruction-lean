import HigherReconstruction.DiagonalBRTVInverseCokerMarkedComponent21

/-! Store the actual inverse-Coker component and its proved marked-arrow
read together. Concrete callers can infer this whole value before
accessing the dependent morphism and proof. -/
namespace HigherReconstruction.PointRecovery.Morita
open _root_.CategoryTheory
universe u v w z
variable {C : Type u} {D : Type v}
variable [_root_.CategoryTheory.Category.{w} C] [_root_.CategoryTheory.Category.{z} D]
variable (S : C ⥤ D) (G : D ⥤ C) (eta : S ⋙ G ≅ 𝟭 C)
variable {X : C} {Y : D}

structure InverseCokerMarkedArrowRead21 (a : S.obj X ≅ Y) (f : S.obj X ⟶ Y) where
  component : G.obj (S.obj X) ⟶ X
  component_read : component = inverseCokerMarkedComponent21 S G eta X
  arrow_read : G.map f ≫ (inverseCokerMarkedIso21 S G eta a).hom = component

def inverseCokerMarkedArrowRead21 (a : S.obj X ≅ Y) (f : S.obj X ⟶ Y) (hf : a.hom = f) :
    InverseCokerMarkedArrowRead21 S G eta a f :=
  ⟨inverseCokerMarkedComponent21 S G eta X, rfl,
    inverseCokerMarkedIso_arrow_component21 S G eta a f hf⟩

namespace InverseCokerMarkedArrowRead21
variable {S G eta}
variable {a : S.obj X ≅ Y} {f : S.obj X ⟶ Y}

theorem arrow_lambda (m : InverseCokerMarkedArrowRead21 S G eta a f) :
    G.map f ≫ (inverseCokerMarkedIso21 S G eta a).hom =
      inverseCokerMarkedComponent21 S G eta X :=
  m.arrow_read.trans m.component_read

end InverseCokerMarkedArrowRead21

#print axioms inverseCokerMarkedArrowRead21
#print axioms InverseCokerMarkedArrowRead21.arrow_lambda
end HigherReconstruction.PointRecovery.Morita
