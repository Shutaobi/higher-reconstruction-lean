import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorProduct21
import HigherReconstruction.DiagonalIntegerSign

/-! The original sign on the actual base-changed cochain, and the
literal Leibniz read on pure products. The input grade i on the left
factor controls the second term. The coefficients contribute no sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar op idP idP_closed)
open DiagonalTower (Cochain)
open DiagonalEnriched.NativeCoefficientTensor21
open scoped TensorProduct
universe u v
open DiagonalWeights DiagonalRight
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I

theorem literalNativeFieldTensor_d_tmul21 (Q : Label F) (n : ℤ) (a : K)
    (x : Ar (castProbe Q) (castProbe Q) n) :
    let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
    (literalNativeFieldTensorSource21 (K:=K) Q).d n (a ⊗ₜ[k] (show X.X n from x)) =
      a ⊗ₜ[k] (show X.X (n+1) from (H (castProbe Q) (castProbe Q)).d n x) := rfl

theorem literalNativeFieldTensor_twist_tmul21 (Q : Label F) (i n : ℤ) (c : K)
    (x : Ar (castProbe Q) (castProbe Q) n) :
    let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
    twist i (c ⊗ₜ[k] (show X.X n from x)) = c ⊗ₜ[k] (show X.X n from twist i x) := by
  let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
  exact (twist_map (TensorProduct.mk k K (X.X n) c) i (show X.X n from x)).symm

theorem literalNativeFieldTensorMul_pure_leibniz21 (Q : Label F) {i j n : ℤ}
    (e : i+j=n) (a b : K) (x : Ar (castProbe Q) (castProbe Q) i)
    (y : Ar (castProbe Q) (castProbe Q) j) :
    let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
    let C := literalNativeFieldTensorSource21 (K:=K) Q
    let x₀ : C.X i := a ⊗ₜ[k] (show X.X i from x)
    let y₀ : C.X j := b ⊗ₜ[k] (show X.X j from y)
    C.d n (literalNativeFieldTensorMul21 (K:=K) Q e x₀ y₀) =
      literalNativeFieldTensorMul21 (K:=K) Q (show i+1+j=n+1 by omega) (C.d i x₀) y₀ +
        twist i (literalNativeFieldTensorMul21 (K:=K) Q (show i+(j+1)=n+1 by omega) x₀ (C.d j y₀)) := by
  simp only [literalNativeFieldTensorMul_tmul21,literalNativeFieldTensor_d_tmul21]
  rw [Characteristic.Upper.op_d e x y,TensorProduct.tmul_add]
  let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
  let w₁ : X.X (n+1) :=
    op (show i+1+j=n+1 by omega) ((H (castProbe Q) (castProbe Q)).d i x) y
  let w₂ : Ar (castProbe Q) (castProbe Q) (n+1) :=
    op (show i+(j+1)=n+1 by omega) x ((H (castProbe Q) (castProbe Q)).d j y)
  exact congrArg (fun z : K ⊗[k] X.X (n+1) => ((a*b) ⊗ₜ[k] w₁) + z)
    (literalNativeFieldTensor_twist_tmul21 (K:=K) Q i (n+1) (a*b) w₂).symm

#print axioms literalNativeFieldTensor_d_tmul21
#print axioms literalNativeFieldTensor_twist_tmul21
#print axioms literalNativeFieldTensorMul_pure_leibniz21
end HigherReconstruction.PointRecovery.Morita.Z2
end
