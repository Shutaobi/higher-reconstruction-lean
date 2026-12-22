import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorProduct21

/-! Actual associative multiplication on the original 9130 cochain.
The native e,d grades and the original order of composition are held
fixed. Field coefficients multiply associatively without a sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar op idP endDG)
open DiagonalWeights
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I

theorem literalNativeFieldTensorMul_assoc21 (Q : Label F)
    {i j r n t : ℤ} (e : i+j=n) (d : n+r=t)
    (x : (literalNativeFieldTensorSource21 (K:=K) Q).X i) (y : (literalNativeFieldTensorSource21 (K:=K) Q).X j)
    (z : (literalNativeFieldTensorSource21 (K:=K) Q).X r) :
    literalNativeFieldTensorMul21 (K:=K) Q d (literalNativeFieldTensorMul21 (K:=K) Q e x y) z =
      literalNativeFieldTensorMul21 (K:=K) Q (show i+(j+r)=t by omega) x
        (literalNativeFieldTensorMul21 (K:=K) Q (rfl : j+r=j+r) y z) := by
  revert y z
  induction x using TensorProduct.induction_on with
  | zero =>
    intro y z
    simp only [map_zero,LinearMap.zero_apply]
  | tmul a x =>
    intro y
    induction y using TensorProduct.induction_on with
    | zero =>
      intro z
      simp only [map_zero,LinearMap.zero_apply]
    | tmul b y =>
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c z =>
        have h : op d (op e x y) z = op (show i+(j+r)=t by omega) x (op rfl y z) :=
          (endDG (castProbe Q)).assoc e d x y z
        simp only [literalNativeFieldTensorMul_tmul21,mul_assoc,h]
      | add z z' hz hz' => simp only [map_add,hz,hz']
    | add y y' hy hy' =>
      intro z
      simp only [map_add,LinearMap.add_apply,hy z,hy' z]
  | add x x' hx hx' =>
    intro y z
    simp only [map_add,LinearMap.add_apply,hx y z,hx' y z]

#print axioms literalNativeFieldTensorMul_assoc21
end HigherReconstruction.PointRecovery.Morita.Z2
end
