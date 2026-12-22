import Mathlib.CategoryTheory.Whiskering
import Mathlib.CategoryTheory.EqToHom

/-! A roof equation transports along a natural isomorphism on
the same source strict arrows, with both object identifications
explicit. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w t
variable {C : Type u} [CategoryTheory.Category.{v} C] {D : Type w} [CategoryTheory.Category.{t} D]

theorem roofEquation_of_natIso31 {F G : C ⥤ D} (e : F ≅ G) {T A B : C}
    (s : T ⟶ A) (g : T ⟶ B) (x : G.obj A ⟶ G.obj B)
    (h : F.map s ≫ ((e.app A).hom ≫ x ≫ (e.app B).inv) = F.map g) : G.map s ≫ x = G.map g := by
  apply (cancel_epi (e.app T).hom).mp
  calc
    _ = ((e.app T).hom ≫ G.map s) ≫ x := (Category.assoc (e.app T).hom (G.map s) x).symm
    _ = (F.map s ≫ (e.app A).hom) ≫ x :=
      congrArg (fun z => z ≫ x) (e.hom.naturality s).symm
    _ = (F.map s ≫ ((e.app A).hom ≫ x ≫ (e.app B).inv)) ≫ (e.app B).hom := by
      simp [Category.assoc]
    _ = F.map g ≫ (e.app B).hom := congrArg (fun z => z ≫ (e.app B).hom) h
    _ = _ := e.hom.naturality g

#print axioms roofEquation_of_natIso31
end HigherReconstruction.PointRecovery.Morita
end
