import Mathlib.RingTheory.TensorProduct.Basic

/-! Expansion of the nested scalar extension, with a possibly noncommutative
last factor. Lean 4.24's bundled algebraic cancellation is only stated
for commutative last factors; its linear cancellation is unrestricted.
Lift its inverse by the genuine multiplication of pure tensors. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable (B A D M : Type u) [CommRing B] [CommRing A] [CommRing D] [Ring M]
variable [Algebra B A] [Algebra B D] [Algebra A D] [IsScalarTower B A D] [Algebra B M]

def actualTwoStageTensorExpand : (D ⊗[B] M) ≃ₐ[D] (D ⊗[A] (A ⊗[B] M)) :=
  AlgEquiv.ofLinearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange B A D D M).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul (fun _ _ _ _ => by simp))

theorem actualTwoStageTensorExpand_tmul (d : D) (f : M) :
    actualTwoStageTensorExpand B A D M (d ⊗ₜ[B] f) = d ⊗ₜ[A] ((1 : A) ⊗ₜ[B] f) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul B A D d f

#print axioms actualTwoStageTensorExpand
#print axioms actualTwoStageTensorExpand_tmul
end HigherReconstruction.D5ActualAffine
end
