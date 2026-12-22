import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorUnitLaws21
import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorAssociativity21
import HigherReconstruction.DiagonalBRTVLiteralNativeFieldTensorAllLeibniz21
import HigherReconstruction.DiagonalDGA

/-! Package only the actual coefficient-extended Upper End. Each field
of the native signed dg algebra is furnished by the corresponding
literal source law; the cochain stays exactly the original 9130 tensor. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}

def literalNativeFieldTensorDGA21 (Q : Label F) : DiagonalDGA.Algebra.{u,u} K where
  c := literalNativeFieldTensorSource21 (K:=K) Q
  u := literalNativeFieldTensorUnit21 (K:=K) Q
  m e := literalNativeFieldTensorMul21 (K:=K) Q e
  du := literalNativeFieldTensorUnit_closed21 (K:=K) Q
  unit x := literalNativeFieldTensorMul_unit21 (K:=K) Q _ x
  assoc e d x y z := literalNativeFieldTensorMul_assoc21 (K:=K) Q e d x y z
  leibniz e x y := literalNativeFieldTensorMul_leibniz21 (K:=K) Q e x y

#print axioms literalNativeFieldTensorDGA21
end HigherReconstruction.PointRecovery.Morita.Z2
end
