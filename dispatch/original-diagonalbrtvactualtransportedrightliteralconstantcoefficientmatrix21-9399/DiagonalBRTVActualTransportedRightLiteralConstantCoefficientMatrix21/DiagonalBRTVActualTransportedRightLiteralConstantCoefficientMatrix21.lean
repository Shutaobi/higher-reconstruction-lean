import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21
import HigherReconstruction.DiagonalBRTVLiteralNativeHomCoefficientTensorChain21

/-! Read the actual transported-Z coefficient chain on a pure tensor
as a raw matrix. This uses its signed chain p, the very same literal
refold and the already checked j_B pure-slot calculation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H Ar)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralConstantCoefficient_matrix21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (c : K) (x : Ar (Z2.castProbe Z.val) (Z2.castProbe Z.val) j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let φ := algebraMap k A₀
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let X := DiagonalTensor.forget φ (Z2.literalNativeScalarEnd21 Z.val)
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    let y : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) j :=
      p.val.app j (c ⊗ₜ[k] (show X.X j from x))
    (Z2.equiv (Z2.castProbe Q₁) (Z2.castProbe Q₁) j y).val =
      (MvPowerSeries.C c : B₀) •
        ((Z2.equiv (Z2.castProbe Z.val) (Z2.castProbe Z.val) j x).val.map g) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let Q := Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 g Q
  let D := Z2.literalNativeScalarEnd21 Q
  let X := DiagonalTensor.forget φ D
  let x₀ : X.X j := x
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let e₁ := Z2.equiv (Z2.castProbe Q₁) (Z2.castProbe Q₁) j
  let b₁ : B₀ := MvPowerSeries.C c
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Q Q
  have h₁ := congrArg (fun y : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) j => (e₁ y).val)
    (p.property j c x₀)
  have h₂ : e₁ (J.app j (b₁ ⊗ₜ[A₀] x)) =
      b₁ • Z2.literalEntryCoeffSlot21 g Q.down.size Q.down.size j
        (Z2.equiv (Z2.castProbe Q) (Z2.castProbe Q) j x) :=
    Z2.literalNativeHomCoefficientTensor_tmul_slot21 Q Q j b₁ x
  exact h₁.trans (congrArg Subtype.val h₂)

#print axioms actualTransportedRightLiteralConstantCoefficient_matrix21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
