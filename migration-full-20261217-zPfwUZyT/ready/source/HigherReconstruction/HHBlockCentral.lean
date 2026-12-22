import HigherReconstruction.HHPrimitiveJoint
import HigherReconstruction.HHPrimitiveTopTest

/-!
# Two-sided scalar annihilation for simple bimodules

Use the two (not necessarily equal) central maps separately. Schur
gives a scalar on each finite-dimensional simple module. A nonzero
such scalar contradicts membership in the Jacobson ideal.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Block
open Module MulOpposite
open scoped TensorProduct Pointwise

universe u
variable {k C R B : Type u} [Field k] [CommRing C] [Algebra k C]
  [Ring R] [Algebra k R] [Algebra C R] [IsScalarTower k C R]
  [Ring B] [Algebra k B]
  (I : Ideal C) (hI : I ≤ Ideal.jacobson ⊥) (eig : EigenInput k)


include hI eig in
theorem kills (φ : C →ₐ[k] B) (central : ∀ c b, φ c * b = b * φ c)
    {V : Type u} [AddCommGroup V] [Module k V] [Module B V] [IsScalarTower k B V]
    [FiniteDimensional k V] [IsSimpleModule B V] {c : C} (hc : c ∈ I) (v : V) :
    φ c • v = 0 := by
  let F : V →ₗ[B] V := {
    toFun x := φ c • x
    map_add' x y := smul_add _ _ _
    map_smul' b x := by
      change φ c • b • x = b • φ c • x
      rw [← mul_smul, central, mul_smul] }
  obtain ⟨μ,hμ⟩ := schur eig F
  have e : φ c • v = μ • v := hμ v
  by_cases h : μ = 0
  · rw [e,h,zero_smul]
  obtain ⟨z,hz⟩ := Ideal.mem_jacobson_iff.mp (hI hc) (algebraMap k C (-μ⁻¹))
  rw [Ideal.mem_bot,sub_eq_zero] at hz
  have hv : v = 0 := by
    calc
      v = φ (z * algebraMap k C (-μ⁻¹) * c + z) • v := by rw [hz,map_one,one_smul]
      _ = 0 := by
        rw [map_add,map_mul,map_mul,add_smul,mul_smul,mul_smul,e,AlgHom.commutes,
            IsScalarTower.algebraMap_smul,smul_smul,neg_mul,inv_mul_cancel₀ h,
            neg_one_smul,smul_neg,neg_add_cancel]
  rw [hv,smul_zero]

def left (k R C : Type u) [Field k] [Ring R] [Algebra k R] [CommRing C]
    [Algebra k C] [Algebra C R] [IsScalarTower k C R] : C →ₐ[k] Env k R :=
  (leftIncl k R).comp (IsScalarTower.toAlgHom k C R)

def right (k R C : Type u) [Field k] [Ring R] [Algebra k R] [CommRing C]
    [Algebra k C] [Algebra C R] [IsScalarTower k C R] : C →ₐ[k] Env k R :=
  (rightIncl k R).comp (IsScalarTower.toAlgHom k C Rᵐᵒᵖ)

theorem left_commutes (c : C) (b : Env k R) :
    left k R C c * b = b * left k R C c :=
  Algebra.commutes c b

theorem right_commutes (c : C) (b : Env k R) :
    right k R C c * b = b * right k R C c := by
  induction b using TensorProduct.induction_on with
  | zero => rw [mul_zero,zero_mul]
  | tmul x y =>
    change (1 ⊗ₜ[k] (algebraMap C Rᵐᵒᵖ c)) * (x ⊗ₜ[k] y) =
      (x ⊗ₜ[k] y) * (1 ⊗ₜ[k] (algebraMap C Rᵐᵒᵖ c))
    rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,mul_one,Algebra.commutes]
  | add x y hx hy => rw [mul_add,add_mul,hx,hy]

end HigherReconstruction.HHPrimitive.Block
