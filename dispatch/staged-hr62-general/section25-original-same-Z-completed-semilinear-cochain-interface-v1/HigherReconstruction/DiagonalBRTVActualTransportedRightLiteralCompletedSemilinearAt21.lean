import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21

/-! Restrict the literal completed tensor comparison to 1 tensor x on
the original marked Z, as a degreewise semilinear map for the actual
coefficient map A₀→B₀. No replacement of the target or use of flatness. -/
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

def actualTransportedRightLiteralCompletedSemilinearAt21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let D := Z2.literalNativeScalarEnd21 Z.val
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    D.X j →ₛₗ[g] E.X j := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  change D.X j →ₛₗ[g] E.X j
  refine
    { toFun := fun x => J.app j ((1 : B₀) ⊗ₜ[A₀] x)
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    change J.app j ((1 : B₀) ⊗ₜ[A₀] (x+y)) =
      J.app j ((1 : B₀) ⊗ₜ[A₀] x) + J.app j ((1 : B₀) ⊗ₜ[A₀] y)
    rw [TensorProduct.tmul_add,map_add]
  · intro a x
    change J.app j ((1 : B₀) ⊗ₜ[A₀] (a • x)) =
      g a • J.app j ((1 : B₀) ⊗ₜ[A₀] x)
    calc
      _ = J.app j ((a • (1 : B₀)) ⊗ₜ[A₀] x) :=
        congrArg (J.app j) (TensorProduct.smul_tmul a (1 : B₀) x).symm
      _ = J.app j (g a ⊗ₜ[A₀] x) :=
        congrArg (fun t : B₀ => J.app j (t ⊗ₜ[A₀] x)) (by
          change a • (1 : B₀) = (algebraMap A₀ B₀) a
          rw [Algebra.smul_def,mul_one])
      _ = J.app j (g a • ((1 : B₀) ⊗ₜ[A₀] x)) :=
        congrArg (J.app j) (TensorProduct.tmul_eq_smul_one_tmul (g a) x)
      _ = _ := (J.app j).map_smul _ _

theorem actualTransportedRightLiteralCompletedSemilinearAt_apply21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (x : (Z2.literalNativeScalarEnd21 Z.val).X j) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let J := Z2.literalNativeHomCoefficientTensorChain21
      (algebraMap k A₀) (algebraMap K B₀) Z.val Z.val
    actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z j x =
      J.app j ((1 : B₀) ⊗ₜ[A₀] x) := rfl

#print axioms actualTransportedRightLiteralCompletedSemilinearAt21
#print axioms actualTransportedRightLiteralCompletedSemilinearAt_apply21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
