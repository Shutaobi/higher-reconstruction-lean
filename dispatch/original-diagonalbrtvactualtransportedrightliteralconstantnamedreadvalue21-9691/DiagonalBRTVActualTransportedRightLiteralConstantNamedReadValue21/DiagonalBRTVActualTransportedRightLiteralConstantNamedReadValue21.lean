import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedEndRawReadTypeFit21

/-! Transport the existing exact 9241 value into its named diagonal
read type. Only the type changes by the checked equality. There is
no application to a cycle and no cohomology or flatness conclusion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}

def actualTransportedRightLiteralConstantNamedReadValue21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :
    Z2.literalNativeCompletedConstantTensorReadType21 (K:=K)
      (show Z2.Label F from Z.val) (show Z2.Label F from Z.val) :=
  Eq.mp
    (Z2.literalNativeCompletedEndRawReadType_eq21 (K:=K)
      (show Z2.Label F from Z.val))
    (actualTransportedRightLiteralConstantRawReadValue21 (K:=K) hb Z)

#print axioms actualTransportedRightLiteralConstantNamedReadValue21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
