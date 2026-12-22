import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientPureMul21
import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorProduct21

/-! The product of the actual 9130 source is preserved by the already
fixed 9241 chain. Both variables use tensor induction; the pure case
is the strict 9411 signed composition on the exact same labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H Ar)
open DiagonalTower (Chain)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralConstantCoefficient_all_mul21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    {i j n : ℤ} (e : i+j=n) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let C := Z2.literalNativeFieldTensorSource21 (K:=K) Z.val
    let ψ := algebraMap K B₀
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    ∀ (x : C.X i) (y : C.X j),
    p.val.app n (Z2.literalNativeFieldTensorMul21 (K:=K) Z.val e x y) =
      Z2.literalNativeRestrictedComposition21 ψ Q₁ e (p.val.app i x) (p.val.app j y) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let C := Z2.literalNativeFieldTensorSource21 (K:=K) Z.val
  let ψ := algebraMap K B₀
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let Y := DiagonalTensor.forget ψ (H (Z2.castProbe Q₁) (Z2.castProbe Q₁))
  let Φ : Chain C Y := (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
  let M : C.X i →ₗ[K] C.X j →ₗ[K] C.X n := Z2.literalNativeFieldTensorMul21 (K:=K) Z.val e
  let N : Y.X i →ₗ[K] Y.X j →ₗ[K] Y.X n := Z2.literalNativeRestrictedComposition21 ψ Q₁ e
  change ∀ (x : C.X i) (y : C.X j), Φ.app n (M x y) = N (Φ.app i x) (Φ.app j y)
  intro x
  induction x using TensorProduct.induction_on with
  | zero =>
    intro y
    simp only [map_zero,LinearMap.zero_apply]
  | tmul a x =>
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b y =>
      change Φ.app n (Z2.literalNativeFieldTensorMul21 (K:=K) Z.val e (a ⊗ₜ[k] x) (b ⊗ₜ[k] y)) =
        N (Φ.app i (a ⊗ₜ[k] x)) (Φ.app j (b ⊗ₜ[k] y))
      rw [Z2.literalNativeFieldTensorMul_tmul21]
      exact actualTransportedRightLiteralConstantCoefficient_pure_mul21 (K:=K) hb Z e a b x y
    | add y y' hy hy' => simp only [map_add,hy,hy']
  | add x x' hx hx' =>
    intro y
    simp only [map_add,LinearMap.add_apply,hx y,hx' y]

#print axioms actualTransportedRightLiteralConstantCoefficient_all_mul21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
