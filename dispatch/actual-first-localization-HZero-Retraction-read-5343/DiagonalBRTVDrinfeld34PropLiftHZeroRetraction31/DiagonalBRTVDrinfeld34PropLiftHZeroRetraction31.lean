import HigherReconstruction.DiagonalBRTVDrinfeld34LiftHZeroRetraction31

/-! A predicate stable under the exact projected strict identity
retraction is invariant under a same-label-category H⁰ isomorphism. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {C D : Type*} [Category C] [Category D]

theorem drinfeld34PropLiftHZeroRetraction31 (J : C ⥤ D) (P : C → Prop) {A B : C}
    (hf : Function.Surjective (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B)))
    (hg : Function.Surjective (J.map : (B ⟶ A) → (J.obj B ⟶ J.obj A)))
    (hr : ∀ (f : A ⟶ B) (g : B ⟶ A), J.map (f ≫ g) = J.map (𝟙 A) → P B → P A)
    (e : J.obj A ≅ J.obj B) : P B → P A := by
  obtain ⟨f,g,h⟩ := drinfeld34LiftHZeroRetraction31 J hf hg e
  exact hr f g h

#print axioms drinfeld34PropLiftHZeroRetraction31
end HigherReconstruction.PointRecovery.Morita
end
