import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantRawReadValue21
import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedConstantReadType21

/-! The old raw diagonal type and the named read interface at (Q,Q)
use the same source End, the very target of j_B, and the same constant
series. Check that type identification without evaluating a chain. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}

theorem literalNativeCompletedEndRawReadType_eq21 (Q : Label F) :
    literalNativeCompletedEndRawReadType21 (K:=K) Q =
      literalNativeCompletedConstantTensorReadType21 (K:=K) Q Q := rfl

#print axioms literalNativeCompletedEndRawReadType_eq21
end HigherReconstruction.PointRecovery.Morita.Z2
end
