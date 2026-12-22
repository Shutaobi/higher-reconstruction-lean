import D5ActualDualTensorViaChosenComparisons

/-! The chosen trivial summand is preserved under arbitrary scalar
base change of the same paired chart sections. The dual unit and
projection use the actual two supplied section comparisons, not a
reselected summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u v w z
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable {N : Type z} [AddCommGroup N] [Module R N]
variable {M₂ : Type w} [AddCommGroup M₂] [Module A M₂]
variable {N₂ : Type z} [AddCommGroup N₂] [Module A N₂]

theorem actualTensorDualOfChosenComparisons_reads_unit
    (d : N ≃ₗ[R] Module.Dual R M)
    (eM : (A ⊗[R] M) ≃ₗ[A] M₂) (eN : (A ⊗[R] N) ≃ₗ[A] N₂)
    (vN : N) (pM : Module.Dual R M) (pM₂ : Module.Dual A M₂)
    (old : d vN = pM)
    (reads : ∀ (b : A) (x : M), pM₂ (eM (b ⊗ₜ[R] x)) = b * algebraMap R A (pM x)) :
    actualTensorDualOfChosenComparisons d eM eN (eN ((1 : A) ⊗ₜ[R] vN)) = pM₂ := by
  let F := actualTensorDualOfChosenComparisons d eM eN (eN ((1 : A) ⊗ₜ[R] vN))
  have h : F.comp eM.toLinearMap = pM₂.comp eM.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b x
    change actualTensorDualOfChosenComparisons d eM eN (eN ((1 : A) ⊗ₜ[R] vN))
        (eM (b ⊗ₜ[R] x)) = pM₂ (eM (b ⊗ₜ[R] x))
    rw [actualTensorDualOfChosenComparisons_eval, one_mul, old, reads]
  apply LinearMap.ext
  intro y
  calc
    F y = F (eM (eM.symm y)) := congrArg F (eM.apply_symm_apply y).symm
    _ = pM₂ (eM (eM.symm y)) := LinearMap.congr_fun h (eM.symm y)
    _ = pM₂ y := congrArg pM₂ (eM.apply_symm_apply y)

theorem actualTensorDualOfChosenComparisons_reads_projection
    (d : N ≃ₗ[R] Module.Dual R M)
    (eM : (A ⊗[R] M) ≃ₗ[A] M₂) (eN : (A ⊗[R] N) ≃ₗ[A] N₂)
    (vM : M) (pN : Module.Dual R N) (pN₂ : Module.Dual A N₂)
    (old : ∀ y : N, pN y = d y vM)
    (reads : ∀ (a : A) (y : N), pN₂ (eN (a ⊗ₜ[R] y)) = a * algebraMap R A (pN y))
    (y : N₂) :
    pN₂ y = actualTensorDualOfChosenComparisons d eM eN y (eM ((1 : A) ⊗ₜ[R] vM)) := by
  let atv : Module.Dual A M₂ →ₗ[A] A :=
    { toFun := fun f => f (eM ((1 : A) ⊗ₜ[R] vM))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : Module.Dual A N₂ := atv.comp (actualTensorDualOfChosenComparisons d eM eN).toLinearMap
  have h : pN₂.comp eN.toLinearMap = q.comp eN.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a z
    change pN₂ (eN (a ⊗ₜ[R] z)) =
      actualTensorDualOfChosenComparisons d eM eN (eN (a ⊗ₜ[R] z)) (eM ((1 : A) ⊗ₜ[R] vM))
    rw [reads, old, actualTensorDualOfChosenComparisons_eval, mul_one]
  calc
    _ = pN₂ (eN (eN.symm y)) := congrArg pN₂ (eN.apply_symm_apply y).symm
    _ = q (eN (eN.symm y)) := LinearMap.congr_fun h (eN.symm y)
    _ = q y := congrArg q (eN.apply_symm_apply y)
    _ = _ := rfl

#print axioms actualTensorDualOfChosenComparisons_reads_unit
#print axioms actualTensorDualOfChosenComparisons_reads_projection
end HigherReconstruction.D5ActualAffine
end
