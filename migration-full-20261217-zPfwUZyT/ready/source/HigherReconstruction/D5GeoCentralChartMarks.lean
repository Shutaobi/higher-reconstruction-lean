import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! Literal restrictions of projections of the same split bundle. This
requires no preservation of all biproducts and no bijectivity of an End
map: the equations already hold on the originally chosen splitting. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.CentralPush
open CategoryTheory CategoryTheory.Limits
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  {I : Type*} {X : C} {U : I → C}
  (j : ∀ k, U k ⟶ X) (p : ∀ k, X ⟶ U k)

omit [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms] in
theorem own_section (a : I) (h : j a ≫ p a = 𝟙 (U a)) :
    F.map (j a) ≫ F.map (p a ≫ j a) = F.map (j a) := by
  calc
    _ = F.map ((j a ≫ p a) ≫ j a) := by simp only [Functor.map_comp,Category.assoc]
    _ = F.map (j a) := by rw [h,Category.id_comp]

theorem other_section (a k : I) (h : j k ≫ p a = 0) :
    F.map (j k) ≫ F.map (p a ≫ j a) = 0 := by
  calc
    _ = F.map ((j k ≫ p a) ≫ j a) := by simp only [Functor.map_comp,Category.assoc]
    _ = 0 := by rw [h,zero_comp,F.map_zero]

/-- Traverses the literal map on chosen augmentation sections: applying
restriction to a global image equals acting by the restricted projector
on the restricted inclusion. After substituting this audited naturality
square, the marked local equations reduce to the original splitting. -/
theorem chart_projector (a : I)
    {Z : I → D} (res : ∀ k, Z k ⟶ F.obj (U k))
    (act : ∀ k, Z k ⟶ F.obj X)
    (natural : ∀ k, act k = (res k ≫ F.map (j k)) ≫ F.map (p a ≫ j a))
    (own : j a ≫ p a = 𝟙 (U a))
    (other : ∀ k, k ≠ a → j k ≫ p a = 0) :
    act a = res a ≫ F.map (j a) ∧ ∀ k, k ≠ a → act k = 0 := by
  constructor
  · rw [natural,Category.assoc,own_section F j p a own]
  · intro k hk
    rw [natural,Category.assoc,other_section F j p a k (other k hk),comp_zero]

omit [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms] in
/-- Restriction of actual global sections to chart sections is a natural
transformation, so the naturality equation used by chart_projector is
derived, not an extra projector hypothesis. -/
theorem restriction_square (G : C ⥤ D) (η : G ⟶ F) (a k : I) :
    G.map (j k) ≫ G.map (p a ≫ j a) ≫ η.app X =
      (η.app (U k) ≫ F.map (j k)) ≫ F.map (p a ≫ j a) := by
  rw [η.naturality, ← Category.assoc, η.naturality]

theorem natural_chart (G : C ⥤ D) (η : G ⟶ F) (a : I)
    (own : j a ≫ p a = 𝟙 (U a))
    (other : ∀ k, k ≠ a → j k ≫ p a = 0) :
    G.map (j a) ≫ G.map (p a ≫ j a) ≫ η.app X =
      η.app (U a) ≫ F.map (j a) ∧
    ∀ k, k ≠ a → G.map (j k) ≫ G.map (p a ≫ j a) ≫ η.app X = 0 :=
  chart_projector F j p a (fun k => η.app (U k))
    (fun k => G.map (j k) ≫ G.map (p a ≫ j a) ≫ η.app X)
    (restriction_square F j p G η a) own other

#print axioms restriction_square
#print axioms natural_chart
#print axioms own_section
#print axioms other_section
#print axioms chart_projector
end HigherReconstruction.D5Contact.Formal.Geometry.CentralPush
