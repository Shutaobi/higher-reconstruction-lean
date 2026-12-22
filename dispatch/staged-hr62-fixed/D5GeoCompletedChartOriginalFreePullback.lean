import HigherReconstruction.D5GeoCompletedChartTiltSquare

/-! The two readbacks in tilting_on_charts, evaluated at the original
free mark. Both splitting pairs are images of the same original arrows;
the disk and completed objects are not reselected. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory
open scoped TensorProduct
universe u v₀ v₁ v₂
variable {B O D R Γ : Type u} [CommRing B] [CommRing O] [CommRing D] [CommRing R]
    [Ring Γ] [Algebra B O] [Algebra B Γ] [Algebra D R] [Algebra D (O ⊗[B] Γ)]
    {C₀ : Type v₀} {C₁ : Type v₁} {C₂ : Type v₂}
    [Category.{u} C₀] [Category.{u} C₁] [Category.{u} C₂]
    [Preadditive C₀] [Preadditive C₁] [Preadditive C₂]
    [Linear B C₀] [Linear D C₁] [Linear R C₂]

theorem chartPullback_readbacks_originalFreeSplit
    (F : C₀ ⥤ C₁) (P : C₁ ⥤ C₂) {Y X : C₀}
    (original : Γ ≃ₐ[B] End X)
    (e : O ⊗[B] Γ ≃ₐ[D] End (F.obj X))
    (q : R ⊗[D] (O ⊗[B] Γ) ≃ₐ[R] End (P.obj (F.obj X)))
    (onDisk : ∀ x : Γ, e ((1 : O) ⊗ₜ[B] x) = F.map (original x))
    (onGerm : ∀ y : O ⊗[B] Γ, q ((1 : R) ⊗ₜ[D] y) = P.map (e y))
    (j : Y ⟶ X) (p : X ⟶ Y) (v₀ : Γ)
    (split : j ≫ p = 𝟙 Y) (mark : original v₀ = p ≫ j) :
    (F.map j ≫ F.map p = 𝟙 (F.obj Y)) ∧
    (e ((1 : O) ⊗ₜ[B] v₀) = F.map p ≫ F.map j) ∧
    (P.map (F.map j) ≫ P.map (F.map p) = 𝟙 (P.obj (F.obj Y))) ∧
    (q ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] v₀)) =
      P.map (F.map p) ≫ P.map (F.map j)) := by
  have ds : F.map j ≫ F.map p = 𝟙 (F.obj Y) := by
    rw [← F.map_comp, split, F.map_id]
  have dm : e ((1 : O) ⊗ₜ[B] v₀) = F.map p ≫ F.map j := by
    rw [onDisk, mark, F.map_comp]
  refine ⟨ds, dm, ?_, ?_⟩
  · rw [← P.map_comp, ds, P.map_id]
  · rw [onGerm, dm, P.map_comp]

#print axioms chartPullback_readbacks_originalFreeSplit

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
