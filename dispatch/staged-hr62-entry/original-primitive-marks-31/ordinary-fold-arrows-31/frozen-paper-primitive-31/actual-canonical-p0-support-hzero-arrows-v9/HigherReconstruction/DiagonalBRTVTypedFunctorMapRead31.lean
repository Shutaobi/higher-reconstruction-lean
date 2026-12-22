import Mathlib.CategoryTheory.Equivalence

/-! A typed map read at the source objects of a functor. The abstract
congruence below lets concrete callers specialize once, rather than
elaborate two dependent target Hom types independently. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w z r s t p
variable {C : Type u} {D : Type v} {E : Type w} {T : Type z}
  [CategoryTheory.Category.{r} C] [CategoryTheory.Category.{s} D]
  [CategoryTheory.Category.{t} E] [CategoryTheory.Category.{p} T]
variable {X Y : C}

/-- The indicated arrow is exactly this functor's map. -/
def typedFunctorMapRead31 (F : C ⥤ D) (f : X ⟶ Y) (g : F.obj X ⟶ F.obj Y) : Prop :=
  F.map (X:=X) (Y:=Y) f = g

theorem typedFunctorMapRead_after31 (J : C ⥤ D) (E₀ : D ⥤ E) (H : E ⥤ T)
    (f : X ⟶ Y) (g : (J ⋙ E₀).obj X ⟶ (J ⋙ E₀).obj Y)
    (h : typedFunctorMapRead31 (J ⋙ E₀) f g) :
    typedFunctorMapRead31 (J ⋙ (E₀ ⋙ H)) f
      (H.map (X:=(J ⋙ E₀).obj X) (Y:=(J ⋙ E₀).obj Y) g) := by
  unfold typedFunctorMapRead31 at h ⊢
  exact congrArg (fun a : (J ⋙ E₀).obj X ⟶ (J ⋙ E₀).obj Y =>
    H.map (X:=(J ⋙ E₀).obj X) (Y:=(J ⋙ E₀).obj Y) a) h

#print axioms typedFunctorMapRead31
#print axioms typedFunctorMapRead_after31
end HigherReconstruction.PointRecovery.Morita
end
