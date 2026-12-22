import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearAt21

/-! Identify the literal graded endpoints of the completed restriction
and the original field-tensor Φ at coefficient 1. No quotient classes
or new comparisons are introduced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralCompletedSemilinear_phiOne21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (x : (Z2.literalNativeScalarEnd21 Z.val).X j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let X := DiagonalTensor.forget (algebraMap k A₀) (Z2.literalNativeScalarEnd21 Z.val)
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    p.val.app j ((1 : K) ⊗ₜ[k] (show X.X j from x)) =
      actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z j x := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let X := DiagonalTensor.forget φ (Z2.literalNativeScalarEnd21 Z.val)
  let x₀ : X.X j := x
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  have h := p.property j (1 : K) x₀
  change p.val.app j ((1 : K) ⊗ₜ[k] x₀) =
    J.app j ((MvPowerSeries.C (1 : K) : B₀) ⊗ₜ[A₀] x) at h
  rw [map_one (MvPowerSeries.C : K →+* B₀)] at h
  exact h.trans (actualTransportedRightLiteralCompletedSemilinearAt_apply21 (K:=K) hb Z j x).symm

#print axioms actualTransportedRightLiteralCompletedSemilinear_phiOne21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
