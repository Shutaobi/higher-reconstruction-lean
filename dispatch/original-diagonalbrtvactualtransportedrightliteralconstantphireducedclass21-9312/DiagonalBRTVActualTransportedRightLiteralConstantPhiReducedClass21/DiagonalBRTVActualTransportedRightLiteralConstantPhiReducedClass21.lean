import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureReducedClass21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21

/-! This is the signed raw Φ of the already given Z on the actual pure
cycle class, separate from all jet-module instances and β. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles cls onCycles onH)
open DiagonalEnriched.NativeCoefficientTensor21
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}

theorem actualTransportedRightLiteralConstantPhiReducedClass21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) j) :
    letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
    let D := Z2.literalNativeScalarEnd21 Z.val
    let φ := algebraMap k (P k I)
    let ψ := algebraMap K (P K I)
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap (P k I) (P K I)) Z.val
    let D₁ := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let E := DiagonalTensor.forget φ D
    let C := nativeCoefficientTensor21 K E
    let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
    let Φ := (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
    let x : cycles C j := nativeCoefficientTensorCycles21 K E j (c ⊗ₜ[k] DiagonalDGA.reduceCycle φ z)
    let y : cycles (nativeCoefficientTensor21 (P K I) D) j :=
      nativeCoefficientTensorCycles21 (P K I) D j ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] z)
    onH Φ j (cls C j x) = DiagonalDGA.reduceH ψ D₁ j (cls D₁ j (onCycles J j y)) := by
  letI : Algebra (P k I) (P K I) := Z2.originalCompletedCoefficientAlgebra21 k K I
  let D : Cochain (P k I) := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k (P k I)
  let ψ := algebraMap K (P K I)
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap (P k I) (P K I)) Z.val
  let D₁ : Cochain (P K I) := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let E := DiagonalTensor.forget φ D
  let C := nativeCoefficientTensor21 K E
  let J : Chain (nativeCoefficientTensor21 (P K I) D) D₁ :=
    Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let Φ : Chain C (DiagonalTensor.forget ψ D₁) := p.val
  have h : Φ.app j (c ⊗ₜ[k] (DiagonalDGA.reduceCycle φ z).val) =
      J.app j ((MvPowerSeries.C c : P K I) ⊗ₜ[P k I] z.val) :=
    p.property j c (DiagonalDGA.reduceCycle φ z).val
  exact nativeCoefficientTensorPureReducedClass21 φ ψ D D₁ j J Φ c
    (MvPowerSeries.C c : P K I) z h

#print axioms actualTransportedRightLiteralConstantPhiReducedClass21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
