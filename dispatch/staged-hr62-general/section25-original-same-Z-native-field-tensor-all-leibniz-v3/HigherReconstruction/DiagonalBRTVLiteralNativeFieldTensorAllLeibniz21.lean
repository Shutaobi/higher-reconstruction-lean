import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorPureLeibniz21

/-! Extend the actual signed pure Leibniz identity to all elements of
the same tensor cochain. Only the left degree i controls the sign. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar op idP endDG)
open DiagonalWeights
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I

theorem literalNativeFieldTensorMul_leibniz21 (Q : Label F)
    {i j n : ℤ} (e : i+j=n)
    (x : (literalNativeFieldTensorSource21 (K:=K) Q).X i) (y : (literalNativeFieldTensorSource21 (K:=K) Q).X j) :
    let C := literalNativeFieldTensorSource21 (K:=K) Q
    C.d n (literalNativeFieldTensorMul21 (K:=K) Q e x y) =
      literalNativeFieldTensorMul21 (K:=K) Q (show i+1+j=n+1 by omega) (C.d i x) y +
        twist i (literalNativeFieldTensorMul21 (K:=K) Q (show i+(j+1)=n+1 by omega) x (C.d j y)) := by
  let C := literalNativeFieldTensorSource21 (K:=K) Q
  have hzero : twist i (0 : C.X (n+1)) = 0 := by
    unfold twist
    split <;> simp
  have hadd (s t : C.X (n+1)) : twist i (s+t) = twist i s + twist i t := by
    unfold twist
    split <;> simp
    exact add_comm (-t) (-s)
  change C.d n (literalNativeFieldTensorMul21 (K:=K) Q e x y) =
    literalNativeFieldTensorMul21 (K:=K) Q (show i+1+j=n+1 by omega) (C.d i x) y +
      twist i (literalNativeFieldTensorMul21 (K:=K) Q (show i+(j+1)=n+1 by omega) x (C.d j y))
  revert y
  induction x using TensorProduct.induction_on with
  | zero =>
    intro y
    simp only [map_zero,LinearMap.zero_apply,hzero,add_zero]
  | tmul a x =>
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero,hzero,add_zero]
    | tmul b y => exact literalNativeFieldTensorMul_pure_leibniz21 (K:=K) Q e a b x y
    | add y y' hy hy' =>
      simp only [map_add,hadd,hy,hy']
      abel
  | add x x' hx hx' =>
    intro y
    simp only [map_add,LinearMap.add_apply,hadd,hx y,hx' y]
    abel

#print axioms literalNativeFieldTensorMul_leibniz21
end HigherReconstruction.PointRecovery.Morita.Z2
end
