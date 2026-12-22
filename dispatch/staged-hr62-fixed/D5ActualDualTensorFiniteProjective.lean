import D5ActualDualTensorBaseChangedFrame
import D5ActualDualTensorFrameBasis

/-! Finite projective duals commute with the literal scalar tensor
without a flatness hypothesis. The equivalence uses the evaluation map
as its forward linear map, and so remembers the original covectors. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct BigOperators
universe u v w z
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M] {I : Type z} [Fintype I]

private def actualCovectorEval {S : Type v} [CommRing S] {N : Type w} [AddCommGroup N]
    [Module S N] (x : N) : Module.Dual S N →ₗ[S] S where
  toFun := fun f => f x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def actualDualTensorFrameInverse (p : I → M) (q : I → Module.Dual R M) :
    Module.Dual A (A ⊗[R] M) →ₗ[A] (A ⊗[R] Module.Dual R M) :=
  ∑ j, (actualCovectorEval ((1 : A) ⊗ₜ[R] p j)).smulRight ((1 : A) ⊗ₜ[R] q j)

private theorem actualDualTensorFrameInverse_apply (p : I → M) (q : I → Module.Dual R M)
    (f : Module.Dual A (A ⊗[R] M)) :
    actualDualTensorFrameInverse p q f = ∑ j, f ((1 : A) ⊗ₜ[R] p j) ⊗ₜ[R] q j := by
  change (∑ j, (actualCovectorEval ((1 : A) ⊗ₜ[R] p j)).smulRight ((1 : A) ⊗ₜ[R] q j)) f = _
  simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

theorem actualDualTensorMap_left_of_frame (p : I → M) (q : I → Module.Dual R M)
    (h : ∀ x : M, ∑ j, q j x • p j = x) :
    Function.LeftInverse (actualDualTensorFrameInverse (A := A) p q)
      (actualDualTensorMap (R := R) (A := A) (M := M)) := by
  have E : (actualDualTensorFrameInverse (A := A) p q).comp actualDualTensorMap = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a f
    change actualDualTensorFrameInverse p q (actualDualTensorMap (a ⊗ₜ[R] f)) = a ⊗ₜ[R] f
    rw [actualDualTensorFrameInverse_apply]
    simp only [actualDualTensorMap_eval, mul_one]
    calc
      _ = ∑ j, a ⊗ₜ[R] (f (p j) • q j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        calc
          _ = (f (p j) • a) ⊗ₜ[R] q j :=
            congrArg (fun d : A => d ⊗ₜ[R] q j)
              ((mul_comm a _).trans (Algebra.smul_def (f (p j)) a).symm)
          _ = _ := TensorProduct.smul_tmul _ _ _
      _ = a ⊗ₜ[R] (∑ j, f (p j) • q j) := by rw [TensorProduct.tmul_sum]
      _ = a ⊗ₜ[R] f := congrArg (fun g : Module.Dual R M => a ⊗ₜ[R] g)
        (actualDualFrame_dualExpansion p q h f)
  intro y
  exact congrArg (fun g : Module.End A (A ⊗[R] Module.Dual R M) => g y) E

theorem actualDualTensorMap_right_of_frame (p : I → M) (q : I → Module.Dual R M)
    (h : ∀ x : M, ∑ j, q j x • p j = x) :
    Function.RightInverse (actualDualTensorFrameInverse (A := A) p q)
      (actualDualTensorMap (R := R) (A := A) (M := M)) := by
  intro f
  rw [actualDualTensorFrameInverse_apply, map_sum]
  simp only [actualDualTensorMap_tmul]
  exact actualDualFrame_dualExpansion
    (fun j => (1 : A) ⊗ₜ[R] p j) (fun j => actualExtendCovector (A := A) (q j))
    (actualDualFrame_tensorExpansion p q h) f

theorem actualDualTensorMap_bijective [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (actualDualTensorMap (R := R) (A := A) (M := M)) := by
  obtain ⟨n, p, q, h⟩ := actualFiniteProjective_has_dualFrame (R := R) (M := M)
  exact ⟨(actualDualTensorMap_left_of_frame (A := A) p q h).injective,
    (actualDualTensorMap_right_of_frame (A := A) p q h).surjective⟩

def actualFiniteProjective_dualTensor [Module.Finite R M] [Module.Projective R M] :
    (A ⊗[R] Module.Dual R M) ≃ₗ[A] Module.Dual A (A ⊗[R] M) :=
  LinearEquiv.ofBijective actualDualTensorMap actualDualTensorMap_bijective

theorem actualFiniteProjective_dualTensor_eval [Module.Finite R M] [Module.Projective R M]
    (a b : A) (f : Module.Dual R M) (x : M) :
    actualFiniteProjective_dualTensor (a ⊗ₜ[R] f) (b ⊗ₜ[R] x) =
      (a * b) * algebraMap R A (f x) :=
  actualDualTensorMap_eval a b f x

#print axioms actualDualTensorMap_left_of_frame
#print axioms actualDualTensorMap_right_of_frame
#print axioms actualDualTensorMap_bijective
#print axioms actualFiniteProjective_dualTensor_eval
end HigherReconstruction.D5ActualAffine
end
