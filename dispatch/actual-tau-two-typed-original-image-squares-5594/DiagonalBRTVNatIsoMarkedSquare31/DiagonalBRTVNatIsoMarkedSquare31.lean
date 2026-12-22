import Mathlib.CategoryTheory.Equivalence

/-! Compose an already checked marked ordinary square with a
specified natural isomorphism, at abstract typed endpoints. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w s
variable {C : Type u} {D : Type v} [CategoryTheory.Category.{w} C]
  [CategoryTheory.Category.{s} D]
variable {F G : C ⥤ D} {X Y : C} {P K : D}

theorem natIso_markedForwardSquare31 (η : F ≅ G) (i : X ⟶ Y)
    (a : G.obj X ≅ P) (b : G.obj Y ≅ K) (j : P ⟶ K)
    (h : G.map i ≫ b.hom = a.hom ≫ j) :
    F.map i ≫ ((η.app Y).trans b).hom = ((η.app X).trans a).hom ≫ j := by
  change F.map i ≫ (η.hom.app Y ≫ b.hom) = (η.hom.app X ≫ a.hom) ≫ j
  calc
    _ = (F.map i ≫ η.hom.app Y) ≫ b.hom := (CategoryTheory.Category.assoc _ _ _).symm
    _ = (η.hom.app X ≫ G.map i) ≫ b.hom :=
      congrArg (fun f => f ≫ b.hom) (η.hom.naturality i)
    _ = η.hom.app X ≫ (G.map i ≫ b.hom) := CategoryTheory.Category.assoc _ _ _
    _ = η.hom.app X ≫ (a.hom ≫ j) := congrArg (fun f => η.hom.app X ≫ f) h
    _ = _ := (CategoryTheory.Category.assoc _ _ _).symm

#print axioms natIso_markedForwardSquare31
end HigherReconstruction.PointRecovery.Morita
end
