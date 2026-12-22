import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorProduct21
import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorUnit21

/-! Both unit laws on the actual 9130 cochain, using the original
Upper unit on pure tensors, then additivity on the same source. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H Ar op idP endDG)
open DiagonalWeights
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I

theorem literalNativeFieldTensorMul_unit21 (Q : Label F) (n : ℤ)
    (x : (literalNativeFieldTensorSource21 (K:=K) Q).X n) :
    let u₀ := literalNativeFieldTensorUnit21 (K:=K) Q
    literalNativeFieldTensorMul21 (K:=K) Q (zero_add n) u₀ x = x ∧
      literalNativeFieldTensorMul21 (K:=K) Q (add_zero n) x u₀ = x := by
  let X := DiagonalTensor.forget (algebraMap k A₀) (literalNativeScalarEnd21 Q)
  let u₀ := literalNativeFieldTensorUnit21 (K:=K) Q
  let id₀ : X.X 0 := idP (castProbe Q)
  change literalNativeFieldTensorMul21 (K:=K) Q (zero_add n) u₀ x = x ∧
    literalNativeFieldTensorMul21 (K:=K) Q (add_zero n) x u₀ = x
  induction x using TensorProduct.induction_on with
  | zero =>
    constructor
    · simp only [map_zero]
    · simp only [map_zero,LinearMap.zero_apply]
  | tmul a x =>
    have hl : op (zero_add n) (idP (castProbe Q)) x = x := ((endDG (castProbe Q)).unit x).1
    have hr : op (add_zero n) x (idP (castProbe Q)) = x := ((endDG (castProbe Q)).unit x).2
    constructor
    · change literalNativeFieldTensorMul21 (K:=K) Q (zero_add n) ((1 : K) ⊗ₜ[k] id₀) (a ⊗ₜ[k] x) =
        a ⊗ₜ[k] x
      rw [literalNativeFieldTensorMul_tmul21,one_mul,hl]
    · change literalNativeFieldTensorMul21 (K:=K) Q (add_zero n) (a ⊗ₜ[k] x) ((1 : K) ⊗ₜ[k] id₀) =
        a ⊗ₜ[k] x
      rw [literalNativeFieldTensorMul_tmul21,mul_one,hr]
  | add x y hx hy =>
    constructor
    · simp only [map_add,hx.1,hy.1]
    · simp only [map_add,LinearMap.add_apply,hx.2,hy.2]

#print axioms literalNativeFieldTensorMul_unit21
end HigherReconstruction.PointRecovery.Morita.Z2
end
