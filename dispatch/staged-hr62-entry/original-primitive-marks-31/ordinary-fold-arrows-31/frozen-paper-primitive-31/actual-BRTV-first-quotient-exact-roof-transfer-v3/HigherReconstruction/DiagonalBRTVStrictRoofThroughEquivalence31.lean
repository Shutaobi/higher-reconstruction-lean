import HigherReconstruction.DiagonalBRTVRoofEquationNatIso31
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-! Any ordinary equivalence over the same strict source transfers
each strict roof, preserving the actual source denominator and
arrow equation. Work at abstract categories before specializing to
the large native projective Cohs table. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe u v w t a b
variable {C : Type u} [CategoryTheory.Category.{v} C] {D : Type w} [CategoryTheory.Category.{t} D]
variable {E : Type a} [CategoryTheory.Category.{b} E]

def StrictRoofAt31 (W : MorphismProperty C) (J : C ⥤ D)
    {A B : C} (f : J.obj A ⟶ J.obj B) : Prop :=
  ∃ (T : C) (s : T ⟶ A) (g : T ⟶ B), W s ∧ J.map s ≫ f = J.map g

theorem strictRoof_of_equivalence31 {W : MorphismProperty C} {q : C ⥤ D} {J : C ⥤ E}
    (e : D ≌ E) (n : q ⋙ e.functor ≅ J)
    (h : ∀ {A B : C} (f : q.obj A ⟶ q.obj B), StrictRoofAt31 W q f)
    {A B : C} (f : J.obj A ⟶ J.obj B) : StrictRoofAt31 W J f := by
  let y : (q ⋙ e.functor).obj A ⟶ (q ⋙ e.functor).obj B := (n.app A).hom ≫ f ≫ (n.app B).inv
  obtain ⟨v,hv⟩ := e.functor.map_surjective y
  obtain ⟨T,s,g,hs,hr⟩ := h (A:=A) (B:=B) v
  have eh : (q ⋙ e.functor).map s ≫ y = (q ⋙ e.functor).map g := by
    change e.functor.map (q.map s) ≫ y = e.functor.map (q.map g)
    rw [← hv,← e.functor.map_comp,hr]
  exact ⟨T,s,g,hs,roofEquation_of_natIso31 n s g f eh⟩

#print axioms StrictRoofAt31
#print axioms strictRoof_of_equivalence31
end HigherReconstruction.PointRecovery.Morita
end
