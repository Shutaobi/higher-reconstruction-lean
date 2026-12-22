import D5GeoKMNamedPrincipalLocalizationPushout

/-! Categorical comparison of two actual pushouts with the same
right side. Elaboration keeps the five types abstract, avoiding
definitional comparison of concrete completed localization towers. -/
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalChangeLeftPushout
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C]
variable {R A A' B X X' : C}
variable {q : R ⟶ A} {q' : R ⟶ A'} {g : R ⟶ B}
variable {p : A ⟶ X} {m : B ⟶ X} {p' : A' ⟶ X'} {m' : B ⟶ X'}
private theorem changeOldPushout_square
    (P' : IsPushout q' g p' m') (a : A ⟶ A') (h : q ≫ a = q') : q ≫ (a ≫ p') = g ≫ m' := by
  rw [← Category.assoc, h, P'.w]

variable (P : IsPushout q g p m) (P' : IsPushout q' g p' m') (a : A ⟶ A') (h : q ≫ a = q')

def changeOldPushout : X ⟶ X' :=
  P.desc (a ≫ p') m' (changeOldPushout_square P' a h)

theorem changeOldPushout_old : p ≫ changeOldPushout P P' a h = a ≫ p' :=
  P.inl_desc _ _ (changeOldPushout_square P' a h)

theorem changeOldPushout_base : m ≫ changeOldPushout P P' a h = m' :=
  P.inr_desc _ _ (changeOldPushout_square P' a h)

#print axioms changeOldPushout_old
#print axioms changeOldPushout_base
end HigherReconstruction.D5Contact.HROriginalChangeLeftPushout
