import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearAt21

/-! The same degreewise semilinear read respects the original signed
differentials, by 9217 on 1 tensor x. -/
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

theorem actualTransportedRightLiteralCompletedSemilinear_comm21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (x : (Z2.literalNativeScalarEnd21 Z.val).X j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let D := Z2.literalNativeScalarEnd21 Z.val
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    E.d j (actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z j x) =
      actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z (j+1) (D.d j x) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let J := Z2.literalNativeHomCoefficientTensorChain21
    (algebraMap k A₀) (algebraMap K B₀) Z.val Z.val
  change E.d j (actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z j x) =
    actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z (j+1) (D.d j x)
  have hL : actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z j x =
      J.app j ((1 : B₀) ⊗ₜ[A₀] x) :=
    actualTransportedRightLiteralCompletedSemilinearAt_apply21 (K:=K) hb Z j x
  have hR : actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z (j+1) (D.d j x) =
      J.app (j+1) ((1 : B₀) ⊗ₜ[A₀] (D.d j x)) :=
    actualTransportedRightLiteralCompletedSemilinearAt_apply21 (K:=K) hb Z (j+1) (D.d j x)
  have h := J.comm j ((1 : B₀) ⊗ₜ[A₀] x)
  change E.d j (J.app j ((1 : B₀) ⊗ₜ[A₀] x)) =
    J.app (j+1) ((D.d j).baseChange B₀ ((1 : B₀) ⊗ₜ[A₀] x)) at h
  rw [LinearMap.baseChange_tmul] at h
  exact (congrArg (fun y : E.X j => E.d j y) hL).trans (h.trans hR.symm)

#print axioms actualTransportedRightLiteralCompletedSemilinear_comm21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
