import HigherReconstruction.D5GeoCompletedChartTiltSquare

/-! Pullback of each chosen summand and its projector, in composition
order. In particular the extending idempotent is not picked after
forming the completed algebra. No projectivity or direct-sum
hypothesis is imposed at either changed object. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open CategoryTheory
open scoped TensorProduct
universe u v₀ v₁ v₂
set_option maxHeartbeats 800000
set_option maxRecDepth 7600
attribute [local instance high] Algebra.toModule
variable {B O D R Γ : Type u} [CommRing B] [CommRing O] [CommRing D] [CommRing R] [Ring Γ]
  [Algebra B O] [Algebra B Γ] [Algebra D (O ⊗[B] Γ)] [Algebra D R]
  {C₀ : Type v₀} {C₁ : Type v₁} {C₂ : Type v₂}
  [Category.{u} C₀] [Category.{u} C₁] [Category.{u} C₂]
  [Preadditive C₀] [Preadditive C₁] [Preadditive C₂]
  [Linear B C₀] [Linear D C₁] [Linear R C₂]
  (F : C₀ ⥤ C₁) (P : C₁ ⥤ C₂) {X : C₀}
  (original : Γ ≃ₐ[B] End X) (e : O ⊗[B] Γ ≃ₐ[D] End (F.obj X))
  (q : R ⊗[D] (O ⊗[B] Γ) ≃ₐ[R] End (P.obj (F.obj X)))
  (fe : ∀ x : Γ, e ((1:O) ⊗ₜ[B] x) = F.map (original x))
  (fq : ∀ y : O ⊗[B] Γ, q ((1:R) ⊗ₜ[D] y) = P.map (e y))

include fe fq in
theorem read_all (w : End X) :
    q.symm (P.map (F.map w)) = (1:R) ⊗ₜ[D] ((1:O) ⊗ₜ[B] original.symm w) := by
  apply q.injective
  rw [q.apply_symm_apply,fq,fe,original.apply_symm_apply]

include fe fq in
theorem read_splitting {Y : C₀} (j : Y ⟶ X) (r : X ⟶ Y) (split : j ≫ r = 𝟙 Y)
    (p : Γ) (marked : original p = r ≫ j) :
    P.map (F.map j) ≫ P.map (F.map r) = 𝟙 (P.obj (F.obj Y)) ∧
    q.symm (P.map (F.map r) ≫ P.map (F.map j)) = (1:R) ⊗ₜ[D] ((1:O) ⊗ₜ[B] p) ∧
    p * p = p := by
  refine ⟨?_,?_,?_⟩
  · rw [←P.map_comp,←F.map_comp,split,F.map_id,P.map_id]
  · rw [←P.map_comp,←F.map_comp,←marked,read_all F P original e q fe fq,
      original.symm_apply_apply]
  · apply original.injective
    rw [map_mul,marked,End.mul_def,Category.assoc,←Category.assoc j,split,Category.id_comp]

#print axioms read_all
#print axioms read_splitting
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
