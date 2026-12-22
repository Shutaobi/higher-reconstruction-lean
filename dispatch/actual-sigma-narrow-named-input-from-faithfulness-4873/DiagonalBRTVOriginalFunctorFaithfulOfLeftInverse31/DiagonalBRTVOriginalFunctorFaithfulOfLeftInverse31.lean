import Mathlib.CategoryTheory.Equivalence

/-! Faithfulness follows from the exact functorial left inverse,
without assumptions on the intervening category or objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
universe c d u v
variable {C : Type c} {D : Type d} [Category.{u} C] [Category.{v} D]

theorem originalFunctorFaithfulOfLeftInverse31 (S : C ⥤ D) (G : D ⥤ C)
    (e : S ⋙ G ≅ 𝟭 C) : S.Faithful where
  map_injective := by
    intro A B f g h
    have a : (S ⋙ G).map f = (S ⋙ G).map g := congrArg (fun z => G.map z) h
    have hf := e.hom.naturality f
    have hg := e.hom.naturality g
    apply (cancel_epi (e.hom.app A)).mp
    change e.hom.app A ≫ (𝟭 C).map f = e.hom.app A ≫ (𝟭 C).map g
    exact hf.symm.trans ((congrArg (fun z => z ≫ e.hom.app B) a).trans hg)

#print axioms originalFunctorFaithfulOfLeftInverse31
end HigherReconstruction.PointRecovery.Morita
end
