import Mathlib.CategoryTheory.Localization.Equivalence

/-! Compose two strict localization factorizations before any
concrete dependent localization categories are supplied. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {A B C D T : Type*} [Category A] [Category B] [Category C] [Category D] [Category T]

theorem originalSecondLocalization_comp_fac31
    (p : A ⥤ B) (q : C ⥤ D) (r : A ⥤ C) (s : B ⥤ D) (G : C ⥤ T) (H : D ⥤ T)
    (e₀ : p ⋙ s = r ⋙ q) (e₁ : q ⋙ H = G) : p ⋙ (s ⋙ H) = r ⋙ G := by
  calc
    p ⋙ (s ⋙ H) = (p ⋙ s) ⋙ H := rfl
    _ = (r ⋙ q) ⋙ H := congrArg (fun L : A ⥤ D => L ⋙ H) e₀
    _ = r ⋙ (q ⋙ H) := rfl
    _ = r ⋙ G := congrArg (fun L : C ⥤ T => r ⋙ L) e₁

#print axioms originalSecondLocalization_comp_fac31
end HigherReconstruction.PointRecovery.Morita
end
