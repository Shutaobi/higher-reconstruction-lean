import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorDGA21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientUnit21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientAllMul21

/-! The original actual signed chain becomes a dg algebra morphism when
equipped with the verified source operation. Its underlying chain is
definitionally the same Φ; this assertion concerns one literal End,
not a comparison of the marked functor q_R or a dg Morita assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (endDG)
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralConstantCoefficientDGA21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :
    letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
    let ψ := algebraMap K B₀
    let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
    DiagonalDGA.Morphism ψ (Z2.literalNativeFieldTensorDGA21 (K:=K) Z.val)
      (endDG (Z2.castProbe Q₁)) :=
  { f := (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
    one := actualTransportedRightLiteralConstantCoefficient_unit21 (K:=K) hb Z
    mul := fun e x y => actualTransportedRightLiteralConstantCoefficient_all_mul21 (K:=K) hb Z e x y }

#print axioms actualTransportedRightLiteralConstantCoefficientDGA21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
