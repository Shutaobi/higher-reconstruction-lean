import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Extension of the actual finite-projective cotangent covectors will
use this literal evaluation map. No flatness is needed for the map or
its readback on both actual generators. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u v w
variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
variable {M : Type w} [AddCommGroup M] [Module R M]

def actualExtendCovector (f : Module.Dual R M) : Module.Dual A (A ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A (M →ₗ[R] A) ((Algebra.linearMap R A).comp f))

theorem actualExtendCovector_tmul (f : Module.Dual R M) (a : A) (x : M) :
    actualExtendCovector (A := A) f (a ⊗ₜ[R] x) = a * algebraMap R A (f x) := by
  change TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A (M →ₗ[R] A) ((Algebra.linearMap R A).comp f))
      (a ⊗ₜ[R] x) = _
  simp only [TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

def actualExtendCovectorLinear :
    Module.Dual R M →ₗ[R] Module.Dual A (A ⊗[R] M) where
  toFun := actualExtendCovector
  map_add' f g := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change actualExtendCovector (A := A) (f + g) (a ⊗ₜ[R] x) =
      actualExtendCovector (A := A) f (a ⊗ₜ[R] x) + actualExtendCovector (A := A) g (a ⊗ₜ[R] x)
    simp only [actualExtendCovector_tmul, LinearMap.add_apply, map_add, mul_add]
  map_smul' r f := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change actualExtendCovector (A := A) (r • f) (a ⊗ₜ[R] x) =
      r • actualExtendCovector (A := A) f (a ⊗ₜ[R] x)
    rw [actualExtendCovector_tmul, actualExtendCovector_tmul,
      Algebra.smul_def r (a * algebraMap R A (f x))]
    change a * algebraMap R A (r * f x) = algebraMap R A r * (a * algebraMap R A (f x))
    rw [map_mul]
    ac_rfl

def actualDualTensorMap :
    (A ⊗[R] Module.Dual R M) →ₗ[A] Module.Dual A (A ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton A (Module.Dual R M →ₗ[R] Module.Dual A (A ⊗[R] M))
      actualExtendCovectorLinear)

theorem actualDualTensorMap_tmul (a : A) (f : Module.Dual R M) :
    actualDualTensorMap (a ⊗ₜ[R] f) = a • actualExtendCovector (A := A) f := by
  unfold actualDualTensorMap
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

theorem actualDualTensorMap_eval (a b : A) (f : Module.Dual R M) (x : M) :
    actualDualTensorMap (a ⊗ₜ[R] f) (b ⊗ₜ[R] x) = (a * b) * algebraMap R A (f x) := by
  rw [actualDualTensorMap_tmul]
  change a * actualExtendCovector (A := A) f (b ⊗ₜ[R] x) = _
  rw [actualExtendCovector_tmul, mul_assoc]

#print axioms actualExtendCovector_tmul
#print axioms actualDualTensorMap_tmul
#print axioms actualDualTensorMap_eval
end HigherReconstruction.D5ActualAffine
end
