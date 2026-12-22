import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.CommSq

/-! Convert pointwise existence and uniqueness of linear maps on a
commuting span to the categorical pushout of that same span. -/
noncomputable section
namespace HigherReconstruction
open CategoryTheory CategoryTheory.Limits
universe u

theorem moduleCatIsPushoutOfPointwiseLinearUMP21
    {R : Type u} [CommRing R] {X Y J W : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup J] [Module R J] [AddCommGroup W] [Module R W]
    (f : X →ₗ[R] Y) (g : X →ₗ[R] J)
    (i : Y →ₗ[R] W) (b : J →ₗ[R] W)
    (square : ∀ x, i (f x) = b (g x))
    (universal : ∀ (D : ModuleCat.{u} R) (l : Y →ₗ[R] D) (r : J →ₗ[R] D),
      (∀ x, l (f x) = r (g x)) →
        ∃! m : W →ₗ[R] D, (∀ y, m (i y) = l y) ∧ (∀ z, m (b z) = r z)) :
    IsPushout (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.ofHom i) (ModuleCat.ofHom b) := by
  have hsq : ModuleCat.ofHom f ≫ ModuleCat.ofHom i =
      ModuleCat.ofHom g ≫ ModuleCat.ofHom b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact square x
  let c₀ : PushoutCocone (ModuleCat.ofHom f) (ModuleCat.ofHom g) :=
    PushoutCocone.mk (ModuleCat.ofHom i) (ModuleCat.ofHom b) hsq
  have hc : IsColimit c₀ := by
    refine PushoutCocone.isColimitAux' c₀ ?_
    intro t
    have ht : ∀ x, t.inl.hom (f x) = t.inr.hom (g x) := by
      intro x
      exact congrArg (fun m : ModuleCat.of R X ⟶ t.pt => m.hom x) t.condition
    let Good : (W →ₗ[R] t.pt) → Prop := fun m =>
      (∀ y, m (i y) = t.inl.hom y) ∧ (∀ z, m (b z) = t.inr.hom z)
    have he : ∃ w, Good w ∧ ∀ m, Good m → m = w :=
      universal t.pt t.inl.hom t.inr.hom ht
    let w : W →ₗ[R] t.pt := Classical.choose he
    have hw : Good w ∧ ∀ m, Good m → m = w := Classical.choose_spec he
    refine ⟨ModuleCat.ofHom w, ?_, ?_, ?_⟩
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact hw.1.1 y
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      exact hw.1.2 z
    · intro m hl hr
      apply ModuleCat.hom_ext
      change m.hom = w
      apply hw.2
      exact ⟨fun y =>
        congrArg (fun a : ModuleCat.of R Y ⟶ t.pt => a.hom y) hl,
        fun z => congrArg (fun a : ModuleCat.of R J ⟶ t.pt => a.hom z) hr⟩
  exact IsPushout.of_isColimit (c := c₀) hc

#print axioms moduleCatIsPushoutOfPointwiseLinearUMP21
end HigherReconstruction
end
