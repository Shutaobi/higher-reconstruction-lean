import D5ActualContractionGammaHomNaturality

/-! The actual section scalar readback is contravariantly
functorial for an explicit terminal Spec morphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {B R : CommRingCat.{u}}

theorem nativeActualContractionGammaHom_compSpecMap
    (π : X ⟶ Spec R) (b : B ⟶ R) :
    nativeActualContractionGammaHom (π ≫ Spec.map b) =
      (nativeActualContractionGammaHom π).comp b.hom := by
  ext x
  have h := nativeActualContractionGammaHom_natural
    (π ≫ Spec.map b) π (𝟙 X) b (Category.id_comp _) x
  change (Scheme.Hom.app (𝟙 X : Scheme.Hom X X) (⊤ : X.Opens)).hom (nativeActualContractionGammaHom (π ≫ Spec.map b) x) =
    nativeActualContractionGammaHom π (b.hom x) at h
  rw [Scheme.id_app] at h
  exact h

#print axioms nativeActualContractionGammaHom_compSpecMap
end HigherReconstruction.D5ActualAffine
end
