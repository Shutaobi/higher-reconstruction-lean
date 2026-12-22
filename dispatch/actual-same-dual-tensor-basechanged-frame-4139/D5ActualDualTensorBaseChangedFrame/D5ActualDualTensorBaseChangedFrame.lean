import D5ActualDualTensorCovectors

/-! The very same source dual frame extends to the actual tensor
module, even over a nonflat algebra. The proof tests both sides on the
literal pure tensors, so no generator of a new frame is chosen. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct BigOperators
universe u v w z
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M] {I : Type z} [Fintype I]

theorem actualDualFrame_tensorExpansion (p : I → M) (q : I → Module.Dual R M)
    (h : ∀ x : M, ∑ j, q j x • p j = x) (y : A ⊗[R] M) :
    ∑ j, actualExtendCovector (A := A) (q j) y • ((1 : A) ⊗ₜ[R] p j) = y := by
  let u (j : I) : A ⊗[R] M := (1 : A) ⊗ₜ[R] p j
  let F : Module.End A (A ⊗[R] M) := ∑ j, (actualExtendCovector (A := A) (q j)).smulRight (u j)
  have hF : F = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro b x
    change (∑ j, (actualExtendCovector (A := A) (q j)).smulRight (u j)) (b ⊗ₜ[R] x) =
      b ⊗ₜ[R] x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, actualExtendCovector_tmul]
    calc
      _ = ∑ j, b ⊗ₜ[R] (q j x • p j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        change (b * algebraMap R A (q j x)) • ((1 : A) ⊗ₜ[R] p j) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        calc
          _ = (q j x • b) ⊗ₜ[R] p j :=
            congrArg (fun d : A => d ⊗ₜ[R] p j)
              ((mul_comm b _).trans (Algebra.smul_def (q j x) b).symm)
          _ = _ := TensorProduct.smul_tmul _ _ _
      _ = b ⊗ₜ[R] (∑ j, q j x • p j) := by rw [TensorProduct.tmul_sum]
      _ = b ⊗ₜ[R] x := congrArg (fun z : M => b ⊗ₜ[R] z) (h x)
  have hread := congrArg (fun g : Module.End A (A ⊗[R] M) => g y) hF
  simpa only [F, u, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply] using hread

#print axioms actualDualFrame_tensorExpansion
end HigherReconstruction.D5ActualAffine
end
