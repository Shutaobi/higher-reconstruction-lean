import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedTensorUnit21

/-! Transport a specified degree-minus-one scalar nullhomotopy to the
literal completed coefficient refold of exactly this Z. This is the
signed native chain equality, before flatness or any cohomology read. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H idP)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralRefoldedScalarBoundary21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (a : A₀) (w : (Z2.literalNativeScalarEnd21 Z.val).X (-1))
    (hw : (Z2.literalNativeScalarEnd21 Z.val).d (-1) w =
      a • idP (Z2.castProbe Z.val)) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let φ := algebraMap k A₀
    let ψ := algebraMap K B₀
    let g := algebraMap A₀ B₀
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
    E.d (-1) (J.app (-1) ((1 : B₀) ⊗ₜ[A₀] w)) = g a • idP (Z2.castProbe Q₁) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let g := algebraMap A₀ B₀
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let D := Z2.literalNativeScalarEnd21 Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let e₀ : D.X 0 := idP (Z2.castProbe Z.val)
  let e₁ : E.X 0 := idP (Z2.castProbe Q₁)
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let t := (1 : B₀) ⊗ₜ[A₀] w
  have hu : J.app 0 ((1 : B₀) ⊗ₜ[A₀] e₀) = e₁ :=
    actualTransportedRightLiteralCompletedTensor_unit21 (K:=K) hb Z
  have hJ := J.comm (-1) t
  change E.d (-1) (J.app (-1) t) =
    J.app 0 ((D.d (-1)).baseChange B₀ ((1 : B₀) ⊗ₜ[A₀] w)) at hJ
  rw [LinearMap.baseChange_tmul, hw] at hJ
  change E.d (-1) (J.app (-1) t) = g a • e₁
  calc
    _ = J.app 0 ((1 : B₀) ⊗ₜ[A₀] (a • e₀)) := hJ
    _ = J.app 0 ((a • (1 : B₀)) ⊗ₜ[A₀] e₀) :=
      congrArg (J.app 0) (TensorProduct.smul_tmul a (1 : B₀) e₀).symm
    _ = J.app 0 (g a ⊗ₜ[A₀] e₀) :=
      congrArg (fun t₀ : B₀ => J.app 0 (t₀ ⊗ₜ[A₀] e₀)) (by
        change a • (1 : B₀) = (algebraMap A₀ B₀) a
        rw [Algebra.smul_def,mul_one])
    _ = J.app 0 (g a • ((1 : B₀) ⊗ₜ[A₀] e₀)) :=
      congrArg (J.app 0) (TensorProduct.tmul_eq_smul_one_tmul (g a) e₀)
    _ = g a • J.app 0 ((1 : B₀) ⊗ₜ[A₀] e₀) := (J.app 0).map_smul _ _
    _ = _ := congrArg (fun y : E.X 0 => g a • y) hu

#print axioms actualTransportedRightLiteralRefoldedScalarBoundary21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
