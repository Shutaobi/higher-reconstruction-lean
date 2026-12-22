import D5ActualDualTensorFiniteProjective

/-! The section base-change maps of the two already chosen bundles
determine the dual identification on their new charts. Pairing is
evaluated on both actual scalar generators. No new dual bundle or
independent identification on the target chart is chosen here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u v w z
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {N : Type z} [AddCommGroup N] [Module R N]
variable {M₂ : Type w} [AddCommGroup M₂] [Module A M₂]
variable {N₂ : Type z} [AddCommGroup N₂] [Module A N₂]
variable [Module.Finite R M] [Module.Projective R M]

def actualDualPrecomposeEquiv (e : (A ⊗[R] M) ≃ₗ[A] M₂) :
    Module.Dual A (A ⊗[R] M) ≃ₗ[A] Module.Dual A M₂ :=
  LinearEquiv.ofLinear e.symm.toLinearMap.dualMap e.toLinearMap.dualMap
    (LinearMap.ext fun f => LinearMap.ext fun x =>
      congrArg f (e.apply_symm_apply x))
    (LinearMap.ext fun f => LinearMap.ext fun x =>
      congrArg f (e.symm_apply_apply x))

def actualTensorDualOfChosenComparisons
    (d : N ≃ₗ[R] Module.Dual R M)
    (eM : (A ⊗[R] M) ≃ₗ[A] M₂) (eN : (A ⊗[R] N) ≃ₗ[A] N₂) :
    N₂ ≃ₗ[A] Module.Dual A M₂ :=
  eN.symm.trans ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) d).trans
    ((actualFiniteProjective_dualTensor (R := R) (A := A) (M := M)).trans
      (actualDualPrecomposeEquiv eM)))

theorem actualTensorDualOfChosenComparisons_eval
    (d : N ≃ₗ[R] Module.Dual R M)
    (eM : (A ⊗[R] M) ≃ₗ[A] M₂) (eN : (A ⊗[R] N) ≃ₗ[A] N₂)
    (a b : A) (y : N) (x : M) :
    actualTensorDualOfChosenComparisons d eM eN (eN (a ⊗ₜ[R] y)) (eM (b ⊗ₜ[R] x)) =
      (a * b) * algebraMap R A (d y x) := by
  let E := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) d
  change actualFiniteProjective_dualTensor (E (eN.symm (eN (a ⊗ₜ[R] y))))
    (eM.symm (eM (b ⊗ₜ[R] x))) = _
  rw [eN.symm_apply_apply, eM.symm_apply_apply]
  change actualFiniteProjective_dualTensor
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A) d (a ⊗ₜ[R] y))
      (b ⊗ₜ[R] x) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  exact actualFiniteProjective_dualTensor_eval a b (d y) x

#print axioms actualDualPrecomposeEquiv
#print axioms actualTensorDualOfChosenComparisons_eval
end HigherReconstruction.D5ActualAffine
end
