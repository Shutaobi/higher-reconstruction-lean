import HigherReconstruction.HRFormsRows

/-! Binary shifted operations on the actual homogeneous simplex tensors.
A degree-one bracket anticommutes with the de Rham part of the total
differential. The first slot changes its crossing exponent when hit by d. -/
noncomputable section
namespace HigherReconstruction.HRForms
open OddRoof.DiscChart.Weight
open scoped TensorProduct
variable {k : Type} [Field k] {n m : ℕ}
variable {A B C : Type} [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
set_option maxHeartbeats 1100000

def binary (n : ℕ) (q e f : ℤ) (F : A →ₗ[k] B →ₗ[k] C) :
    (A ⊗[k] ↥(piece k n e)) →ₗ[k] (B ⊗[k] ↥(piece k n f)) →ₗ[k] C ⊗[k] Forms k n :=
  χ k (e*q) • TensorProduct.lift
    ((TensorProduct.mapBilinear k B ↥(piece k n f) C (Forms k n)).compl₁₂ F
      ((LinearMap.mul k (Forms k n)).compl₁₂ (piece k n e).subtype (piece k n f).subtype))

def inputD (k : Type) [Field k] (n : ℕ) (A : Type) [AddCommGroup A] [Module k A] (p e : ℤ) :
    A ⊗[k] ↥(piece k n e) →ₗ[k] A ⊗[k] ↥(piece k n (e+1)) :=
  χ k p • (diffPiece k n e).lTensor A

theorem binary_pure (q e f : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A) (y : B) (a : piece k n e) (b : piece k n f) :
    binary n q e f F (x ⊗ₜ[k] a) (y ⊗ₜ[k] b) =
      χ k (e*q) • (F x y ⊗ₜ[k] (a.val * b.val)) := by
  rw [binary,LinearMap.smul_apply,LinearMap.smul_apply,TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply,TensorProduct.mapBilinear_apply,TensorProduct.map_tmul]
  rfl

theorem binary_pull (θ : Fin (m+1) → Fin (n+1)) (q e f : ℤ)
    (F : A →ₗ[k] B →ₗ[k] C) (x : A ⊗[k] ↥(piece k n e)) (y : B ⊗[k] ↥(piece k n f)) :
    (pull k θ).toLinearMap.lTensor C (binary n q e f F x y) =
      binary m q e f F ((pullPiece k θ e).lTensor A x) ((pullPiece k θ f).lTensor B y) := by
  induction x with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul v a =>
    induction y with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | tmul w b =>
      rw [binary_pure,map_smul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply,map_mul,binary_pure]
      rfl

theorem binary_d (p q e f : ℤ) (F : A →ₗ[k] B →ₗ[k] C)
    (x : A ⊗[k] ↥(piece k n e)) (y : B ⊗[k] ↥(piece k n f)) :
    vertical k n C (p+q+1) (binary n q e f F x y) =
      χ k 1 • binary n q (e+1) f F (inputD k n A p e x) y +
      χ k (1+(p+e)) • binary n q e (f+1) F x (inputD k n B q f y) := by
  induction x with
  | zero => simp
  | add _ _ ha hb =>
    simp only [map_add,LinearMap.add_apply,ha,hb,smul_add]
    abel
  | tmul v a =>
    induction y with
    | zero => simp
    | add _ _ ha hb =>
      simp only [map_add,ha,hb,smul_add]
      abel
    | tmul w b =>
      rw [binary_pure,vertical,LinearMap.smul_apply,map_smul,LinearMap.lTensor_tmul,
        differential_step a.property,TensorProduct.tmul_add,TensorProduct.tmul_smul,smul_add,smul_add,
        inputD,inputD,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul,map_smul,LinearMap.smul_apply,map_smul,binary_pure,binary_pure]
      simp only [← mul_smul,← sign_sum]
      rw [show p+q+1+e*q = 1+(p+(e+1)*q) by ring,
          show p+q+1+(e*q+e) = 1+(p+e)+(q+e*q) by ring]
      rfl

#print axioms binary_pure
#print axioms binary_pull
#print axioms binary_d
end HigherReconstruction.HRForms
