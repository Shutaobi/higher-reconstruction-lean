import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-!
The pinned v4.24 `IsPullback.of_iso` transports using arrows from
the old square to the new one. Work from inverse comparisons without
assuming an API from a newer mathlib release.
-/

open CategoryTheory CategoryTheory.Limits
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackTransportInv
universe u v
variable {C : Type u} [Category.{v} C]

private theorem reverse_hom_square {X Y X' Y' : C} (e : X' ≅ X) (j : Y' ≅ Y)
    {a : X ⟶ Y} {b : X' ⟶ Y'} (h : e.hom ≫ a = b ≫ j.hom) :
    a ≫ j.inv = e.inv ≫ b := by
  apply (cancel_mono j.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

theorem pullback_transport_from_inverse
    {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g)
    {P' X' Y' Z' : C} {fst' : P' ⟶ X'} {snd' : P' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}
    (e₁ : P' ≅ P) (e₂ : X' ≅ X) (e₃ : Y' ≅ Y) (e₄ : Z' ≅ Z)
    (h₁ : e₁.hom ≫ fst = fst' ≫ e₂.hom) (h₂ : e₁.hom ≫ snd = snd' ≫ e₃.hom)
    (hf : e₂.hom ≫ f = f' ≫ e₄.hom) (hg : e₃.hom ≫ g = g' ≫ e₄.hom) :
    IsPullback fst' snd' f' g' :=
  h.of_iso e₁.symm e₂.symm e₃.symm e₄.symm (reverse_hom_square e₁ e₂ h₁)
    (reverse_hom_square e₁ e₃ h₂) (reverse_hom_square e₂ e₄ hf) (reverse_hom_square e₃ e₄ hg)

#print axioms pullback_transport_from_inverse

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMPullbackTransportInv
