import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralCompletedSemilinearCycles21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralRefoldedScalarBoundary21

/-! The image of an original scalar identity cycle retains the specified
degree-minus-one witness and is the coefficient image of the same unit.
This identifies actual cochains, not their cohomology classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalClasses (cycles)
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I
open Characteristic.Upper (idP idP_closed)
open scoped TensorProduct

theorem actualTransportedRightLiteralCompletedSemilinear_scalarCycleBoundary21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (a : A₀) (w : (Z2.literalNativeScalarEnd21 Z.val).X (-1))
    (hw : (Z2.literalNativeScalarEnd21 Z.val).d (-1) w =
      a • idP (Z2.castProbe Z.val)) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let g := algebraMap A₀ B₀
    let D := Z2.literalNativeScalarEnd21 Z.val
    let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
    let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
    let u : cycles D 0 := ⟨idP (Z2.castProbe Z.val), idP_closed (Z2.castProbe Z.val)⟩
    let z := actualTransportedRightLiteralCompletedSemilinearCycles21 (K:=K) hb Z 0 (a • u)
    E.d (-1) (actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z (-1) w) =
      z.val ∧ z.val = g a • idP (Z2.castProbe Q₁) := by
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let g := algebraMap A₀ B₀
  let D := Z2.literalNativeScalarEnd21 Z.val
  let Q₁ := Z2.literalEntryCoeffLabel21 g Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let J := Z2.literalNativeHomCoefficientTensorChain21
    (algebraMap k A₀) (algebraMap K B₀) Z.val Z.val
  let u : cycles D 0 := ⟨idP (Z2.castProbe Z.val), idP_closed (Z2.castProbe Z.val)⟩
  let m := actualTransportedRightLiteralCompletedSemilinearAt21 (K:=K) hb Z
  let z := actualTransportedRightLiteralCompletedSemilinearCycles21 (K:=K) hb Z 0 (a • u)
  have hz : z.val = m 0 (a • idP (Z2.castProbe Z.val)) :=
    actualTransportedRightLiteralCompletedSemilinearCycles_val21 (K:=K) hb Z 0 (a • u)
  have hm : E.d (-1) (m (-1) w) = m 0 (D.d (-1) w) :=
    actualTransportedRightLiteralCompletedSemilinear_comm21 (K:=K) hb Z (-1) w
  have hLift : E.d (-1) (m (-1) w) = z.val :=
    hm.trans ((congrArg (fun t : D.X 0 => m 0 t) hw).trans hz.symm)
  have hAt : m (-1) w = J.app (-1) ((1 : B₀) ⊗ₜ[A₀] w) :=
    actualTransportedRightLiteralCompletedSemilinearAt_apply21 (K:=K) hb Z (-1) w
  have hTransfer : E.d (-1) (J.app (-1) ((1 : B₀) ⊗ₜ[A₀] w)) =
      g a • idP (Z2.castProbe Q₁) :=
    actualTransportedRightLiteralRefoldedScalarBoundary21 (K:=K) hb Z a w hw
  change E.d (-1) (m (-1) w) = z.val ∧ z.val = g a • idP (Z2.castProbe Q₁)
  exact ⟨hLift, hLift.symm.trans
    ((congrArg (fun t : E.X (-1) => E.d (-1) t) hAt).trans hTransfer)⟩

#print axioms actualTransportedRightLiteralCompletedSemilinear_scalarCycleBoundary21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
