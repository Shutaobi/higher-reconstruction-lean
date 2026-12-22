import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantNamedReadValue21
import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedEndNamedPureRead21

/-! The pure cohomology-class read for the tested named value of the
original Φ, at the already recorded Z. The conclusion is inferred
from the package reader; no flatness or right-action comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalClasses (cycles)
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}

def actualTransportedRightLiteralConstantNamedPhiReducedClassWitness21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) j) :=
  Z2.literalNativeCompletedEndNamedReducedClassWitness21 (K:=K)
    (show Z2.Label F from Z.val)
    (actualTransportedRightLiteralConstantNamedReadValue21 (K:=K) hb Z) j c z

#print axioms actualTransportedRightLiteralConstantNamedPhiReducedClassWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
