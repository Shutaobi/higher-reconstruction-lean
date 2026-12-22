import Mathlib.CategoryTheory.Equivalence

/-! Strict representatives of the two legs of an existing H⁰ isomorphism
give a strict retraction up to the exact H⁰ class relation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open CategoryTheory
variable {C D : Type*} [Category C] [Category D]

theorem drinfeld34LiftHZeroRetraction31 (J : C ⥤ D) {A B : C}
    (hf : Function.Surjective (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B)))
    (hg : Function.Surjective (J.map : (B ⟶ A) → (J.obj B ⟶ J.obj A)))
    (e : J.obj A ≅ J.obj B) :
    ∃ (f : A ⟶ B) (g : B ⟶ A), J.map (f ≫ g) = J.map (𝟙 A) := by
  obtain ⟨f,ef⟩ := hf e.hom
  obtain ⟨g,eg⟩ := hg e.inv
  refine ⟨f,g,?_⟩
  rw [J.map_comp,ef,eg,e.hom_inv_id,J.map_id]

#print axioms drinfeld34LiftHZeroRetraction31
end HigherReconstruction.PointRecovery.Morita
end
