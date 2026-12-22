import Mathlib.RingTheory.TensorProduct.Basic

/-! Compose the first tensor End comparison and the completion End
comparison over the genuine intermediate contraction D. The source is
R ⊗[D] (O ⊗[B] E); there is no cancellation across the different
intermediate rings O and D. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B O D R E E' E'' : Type u}
variable [CommRing B] [CommRing O] [CommRing D] [CommRing R]
variable [Ring E] [Ring E'] [Ring E'']
variable [Algebra B O] [Algebra B E] [Algebra D R] [Algebra D (O ⊗[B] E)] [Algebra D E'] [Algebra R E'']
variable (F₁ : (O ⊗[B] E) ≃ₐ[D] E') (F₂ : (R ⊗[D] E') ≃ₐ[R] E'')

def nativeActualTwoStageEndOverContraction : (R ⊗[D] (O ⊗[B] E)) ≃ₐ[R] E'' :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) F₁).trans F₂

theorem nativeActualTwoStageEndOverContraction_tmul (r : R) (z : O ⊗[B] E) :
    nativeActualTwoStageEndOverContraction F₁ F₂ (r ⊗ₜ[D] z) = F₂ (r ⊗ₜ[D] F₁ z) := by
  change F₂ (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) F₁ (r ⊗ₜ[D] z)) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  rfl

theorem nativeActualTwoStageEndOverContraction_projector
    (e₀ : E) (e₀' : E') (e₀'' : E'')
    (read₁ : F₁ ((1 : O) ⊗ₜ[B] e₀) = e₀')
    (read₂ : F₂ ((1 : R) ⊗ₜ[D] e₀') = e₀'') :
    nativeActualTwoStageEndOverContraction F₁ F₂ ((1 : R) ⊗ₜ[D] ((1 : O) ⊗ₜ[B] e₀)) = e₀'' := by
  rw [nativeActualTwoStageEndOverContraction_tmul, read₁, read₂]

#print axioms nativeActualTwoStageEndOverContraction
#print axioms nativeActualTwoStageEndOverContraction_tmul
#print axioms nativeActualTwoStageEndOverContraction_projector
end HigherReconstruction.D5ActualAffine
end
