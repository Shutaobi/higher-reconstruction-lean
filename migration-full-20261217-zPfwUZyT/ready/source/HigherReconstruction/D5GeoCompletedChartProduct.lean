import Mathlib.RingTheory.TensorProduct.Basic

/-! Recovering an algebra comparison from the literal original
generators. The tensor model of the central term can be noncommutative.
No separate equation on the multiplication of global sections is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
open TensorProduct
universe u
variable {U Z Γ A : Type u} [CommRing U] [CommRing Z] [Algebra U Z]
    [Ring Γ] [Algebra U Γ] [Ring A] [Algebra Z A]
    (e : A ≃ₗ[Z] Z ⊗[U] Γ) (ins : Γ →+* A)
    (on : ∀ x : Γ, e (ins x) = (1 : Z) ⊗ₜ[U] x)

include on in
theorem inverse_tmul (a : Z) (x : Γ) : e.symm (a ⊗ₜ[U] x) = a • ins x := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,map_smul,on,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

include on in
theorem inverse_one : e.symm 1 = 1 := by
  rw [Algebra.TensorProduct.one_def,inverse_tmul e ins on,map_one,one_smul]

include on in
theorem inverse_mul (x y : Z ⊗[U] Γ) : e.symm (x*y) = e.symm x * e.symm y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => rw [add_mul,map_add,map_add,add_mul,hx,hz]
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [mul_add,map_add,map_add,mul_add,hy,hz]
    | tmul b n =>
      rw [Algebra.TensorProduct.tmul_mul_tmul,inverse_tmul e ins on,inverse_tmul e ins on,
        inverse_tmul e ins on,map_mul, smul_mul_assoc,mul_smul_comm,mul_smul]

def originalAlgebra (on : ∀ x : Γ, e (ins x) = (1 : Z) ⊗ₜ[U] x) : A ≃ₐ[Z] Z ⊗[U] Γ :=
  (AlgEquiv.ofLinearEquiv e.symm (inverse_one e ins on) (inverse_mul e ins on)).symm

theorem originalAlgebra_apply (x : A) : originalAlgebra e ins on x = e x := rfl

#print axioms inverse_mul
#print axioms originalAlgebra
#print axioms originalAlgebra_apply
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
