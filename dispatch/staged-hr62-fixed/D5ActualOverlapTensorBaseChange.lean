import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Cancellation of the two iterated tensors for a genuine affine
overlap. The two towers use the same source scalar into the final
ring. The pure tensor read is used to identify the resulting map
with the original semilinear restriction, not merely up to iso. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {R S B D M N : Type u}
variable [CommRing R] [CommRing S] [CommRing B] [CommRing D]
variable [Algebra R S] [Algebra R B] [Algebra R D] [Algebra S D] [Algebra B D]
variable [IsScalarTower R S D] [IsScalarTower R B D]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

def nativeActualOverlapTensorBaseChange
    (e : (S ⊗[R] M) ≃ₗ[S] N) :
    (D ⊗[B] (B ⊗[R] M)) ≃ₗ[D] (D ⊗[S] N) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R B D D M).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S D D M).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) e))

theorem nativeActualOverlapTensorBaseChange_tmul
    (e : (S ⊗[R] M) ≃ₗ[S] N) (d : D) (b : B) (x : M) :
    nativeActualOverlapTensorBaseChange e (d ⊗ₜ[B] (b ⊗ₜ[R] x)) =
      (b • d) ⊗ₜ[S] e ((1 : S) ⊗ₜ[R] x) := by
  let F := TensorProduct.AlgebraTensorModule.cancelBaseChange R B D D M
  let G := TensorProduct.AlgebraTensorModule.cancelBaseChange R S D D M
  let E := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) e
  have onB : b • ((1 : B) ⊗ₜ[R] x) = b ⊗ₜ[R] x := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have move : d ⊗ₜ[B] (b ⊗ₜ[R] x) = (b • d) ⊗ₜ[B] ((1 : B) ⊗ₜ[R] x) := by
    calc
      _ = d ⊗ₜ[B] (b • ((1 : B) ⊗ₜ[R] x)) :=
        congrArg (fun y : B ⊗[R] M => d ⊗ₜ[B] y) onB.symm
      _ = _ := (TensorProduct.smul_tmul b d ((1 : B) ⊗ₜ[R] x)).symm
  have readF : F (d ⊗ₜ[B] (b ⊗ₜ[R] x)) = (b • d) ⊗ₜ[R] x := by
    have h : F.symm ((b • d) ⊗ₜ[R] x) = (b • d) ⊗ₜ[B] ((1 : B) ⊗ₜ[R] x) :=
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R B D (b • d) x
    exact (congrArg F (move.trans h.symm)).trans (F.apply_symm_apply _)
  have readG : G.symm ((b • d) ⊗ₜ[R] x) = (b • d) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x) :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R S D (b • d) x
  change E (G.symm (F (d ⊗ₜ[B] (b ⊗ₜ[R] x)))) = _
  rw [readF, readG]
  change TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) e
    ((b • d) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] x)) = _
  rw [TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]

#print axioms nativeActualOverlapTensorBaseChange
#print axioms nativeActualOverlapTensorBaseChange_tmul
end HigherReconstruction.D5ActualAffine
end
