import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientUnit21

/-! Read the original unit directly in the completed tensor chain of
this same Z. The field-tensor unit and the completed tensor unit are
the same by the checked pure constant read at c=1. -/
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

theorem actualTransportedRightLiteralCompletedTensor_unit21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let φ := algebraMap k A₀
    let ψ := algebraMap K B₀
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
    J.app 0 ((1 : B₀) ⊗ₜ[A₀] idP (Z2.castProbe Z.val)) = idP (Z2.castProbe Q₁) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let D := Z2.literalNativeScalarEnd21 Z.val
  let X := DiagonalTensor.forget φ D
  let x : X.X 0 := idP (Z2.castProbe Z.val)
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  have h := p.property 0 (1 : K) x
  change p.val.app 0 ((1 : K) ⊗ₜ[k] x) =
    J.app 0 ((MvPowerSeries.C (1 : K) : B₀) ⊗ₜ[A₀] idP (Z2.castProbe Z.val)) at h
  rw [map_one (MvPowerSeries.C : K →+* B₀)] at h
  have hu : p.val.app 0 ((1 : K) ⊗ₜ[k] x) = idP (Z2.castProbe Q₁) :=
    actualTransportedRightLiteralConstantCoefficient_unit21 (K:=K) hb Z
  exact h.symm.trans hu

#print axioms actualTransportedRightLiteralCompletedTensor_unit21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
