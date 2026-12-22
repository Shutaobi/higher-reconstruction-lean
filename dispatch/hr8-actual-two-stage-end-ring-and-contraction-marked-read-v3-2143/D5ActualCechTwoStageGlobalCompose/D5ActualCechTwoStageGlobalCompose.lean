import D5ActualCechSameCoverHZeroWithRead
import D5ActualNoncommTwoStageTensorExpand

/-! Compose the two comparisons of the same intermediate actual End(T').
This uses the algebra tower B → A → D and the natural cancellation of a
nested tensor. It does not replace either comparison by an abstract
isomorphism or complete the terms of an affine row separately. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
variable {X Y Z : Scheme.{u}} {B A D : Type u}
variable [CommRing B] [CommRing A] [CommRing D]
variable [Algebra B A] [Algebra A D] [Algebra B D] [IsScalarTower B A D]
variable {m : ℕ} {g : Y ⟶ X} {k : Z ⟶ Y} {U : Fin m → X.Opens}
variable {T : X.Modules} {T' : Y.Modules} {T'' : Z.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)}
variable {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {aZ : D →+* chartRing (⊤ : Z.Opens)}
variable {C₁ : NativeActualCechPullbackData g U T T' aX aY}
variable {C₂ : NativeActualCechPullbackData k (nativeActualInverseAtlas g U) T' T'' aY aZ}
variable {P : NativeActualCechLocalizedFaces U T}
variable {Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T'}

def completedRingIso
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : Algebra D (End T'') := nativeActualGlobalEndBaseAlgebra aZ T''
    (D ⊗[B] End T) ≃ₐ[D] End T'' := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : Algebra D (End T'') := nativeActualGlobalEndBaseAlgebra aZ T''
  let e₁ : (A ⊗[B] End T) ≃ₐ[A] End T' := H₁.ringIso
  let e₂ : (D ⊗[A] End T') ≃ₐ[D] End T'' := H₂.ringIso
  exact ((actualTwoStageTensorExpand B A D (End T)).trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) e₁)).trans e₂

theorem completedRingIso_tmul
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q)
    (d : D) (f : End T) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
    H₁.completedRingIso H₂ (d ⊗ₜ[B] f) =
      H₂.ringIso (d ⊗ₜ[A] H₁.ringIso ((1 : A) ⊗ₜ[B] f)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  letI : Algebra D (End T'') := nativeActualGlobalEndBaseAlgebra aZ T''
  change H₂.ringIso
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : D ≃ₐ[D] D) H₁.ringIso)
      (actualTwoStageTensorExpand B A D (End T) (d ⊗ₜ[B] f))) = _
  rw [actualTwoStageTensorExpand_tmul, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul] <;> rfl

#print axioms completedRingIso
#print axioms completedRingIso_tmul
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
