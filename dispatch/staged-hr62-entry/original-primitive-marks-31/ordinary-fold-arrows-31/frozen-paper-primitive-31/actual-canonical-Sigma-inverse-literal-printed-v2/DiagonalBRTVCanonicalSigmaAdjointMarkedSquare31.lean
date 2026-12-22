import HigherReconstruction.DiagonalBRTVOriginalRouteHZeroEquiv31

/-! The precise mate-inverse square in H⁰. This moves an already proved
natural-square identity through the same ordinary equivalence; it does
not produce any new marked dg comparison. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w z
variable {C : Type u} {D : Type v} [CategoryTheory.Category.{w} C] [CategoryTheory.Category.{z} D]

def canonicalSigmaAdjointMarkIso31 (E : C ≌ D) {X : C} {P : D}
    (α : E.functor.obj X ≅ P) : X ≅ E.inverse.obj P :=
  (E.unitIso.app X).trans (E.inverse.mapIso α)

theorem canonicalSigmaAdjointMarkedSquare31 (E : C ≌ D)
    {X Y : C} {P Q : D} (α : E.functor.obj X ≅ P) (β : E.functor.obj Y ≅ Q)
    (f : X ⟶ Y) (g : P ⟶ Q)
    (h : E.functor.map f ≫ β.hom = α.hom ≫ g) :
    f ≫ (canonicalSigmaAdjointMarkIso31 E β).hom =
      (canonicalSigmaAdjointMarkIso31 E α).hom ≫ E.inverse.map g := by
  change f ≫ (E.unitIso.hom.app Y ≫ E.inverse.map β.hom) =
    (E.unitIso.hom.app X ≫ E.inverse.map α.hom) ≫ E.inverse.map g
  have hn : f ≫ E.unitIso.hom.app Y =
      E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f) :=
    E.unitIso.hom.naturality f
  calc
    _ = (f ≫ E.unitIso.hom.app Y) ≫ E.inverse.map β.hom := (CategoryTheory.Category.assoc _ _ _).symm
    _ = (E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f)) ≫ E.inverse.map β.hom :=
      congrArg (fun t => t ≫ E.inverse.map β.hom) hn
    _ = E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f ≫ β.hom) := by
      rw [E.inverse.map_comp, CategoryTheory.Category.assoc]
    _ = E.unitIso.hom.app X ≫ E.inverse.map (α.hom ≫ g) := by rw [h]
    _ = _ := by rw [E.inverse.map_comp, CategoryTheory.Category.assoc]

#print axioms canonicalSigmaAdjointMarkIso31
#print axioms canonicalSigmaAdjointMarkedSquare31
end HigherReconstruction.PointRecovery.Morita
end
