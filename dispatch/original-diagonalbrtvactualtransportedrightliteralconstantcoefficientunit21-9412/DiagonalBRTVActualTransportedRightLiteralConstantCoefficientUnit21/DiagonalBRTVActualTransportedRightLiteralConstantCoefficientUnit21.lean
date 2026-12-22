import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientMatrix21
import HigherReconstruction.DiagonalBRTVMatrixDG

/-! The pure tensor of the true identity is sent to the identity of the
same literal refold's native End. No already-installed tensor algebra
structure is used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H Ar op idP)
open SYStalk.OmegaCup31
open scoped TensorProduct
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

theorem actualTransportedRightLiteralConstantCoefficient_unit21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let X := DiagonalTensor.forget (algebraMap k A₀) (Z2.literalNativeScalarEnd21 Z.val)
    let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
    let src : X.X 0 := idP (Z2.castProbe Z.val)
    let y : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) 0 := p.val.app 0 ((1 : K) ⊗ₜ[k] src)
    y = idP (Z2.castProbe Q₁) := by
  classical
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let X := DiagonalTensor.forget (algebraMap k A₀) (Z2.literalNativeScalarEnd21 Z.val)
  let p := actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z
  let src : X.X 0 := idP (Z2.castProbe Z.val)
  let y : Ar (Z2.castProbe Q₁) (Z2.castProbe Q₁) 0 := p.val.app 0 ((1 : K) ⊗ₜ[k] src)
  apply Z2.injective
  calc
    _ = (MvPowerSeries.C (1 : K) : B₀) • (Z2.matrix (idP (Z2.castProbe Z.val))).map g :=
      actualTransportedRightLiteralConstantCoefficient_matrix21 (K:=K) hb Z 0 1 (idP (Z2.castProbe Z.val))
    _ = 1 := by
      rw [map_one (MvPowerSeries.C : K →+* B₀), one_smul, Z2.identity (Z2.castProbe Z.val)]
      ext a b : 1
      change g ((1 : Matrix Z.val.down.size.idx Z.val.down.size.idx A₀) a b) =
        (1 : Matrix Z.val.down.size.idx Z.val.down.size.idx B₀) a b
      by_cases h : a = b <;> simp [Matrix.one_apply,h]
    _ = Z2.matrix (idP (Z2.castProbe Q₁)) := (Z2.identity (Z2.castProbe Q₁)).symm

#print axioms actualTransportedRightLiteralConstantCoefficient_unit21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
