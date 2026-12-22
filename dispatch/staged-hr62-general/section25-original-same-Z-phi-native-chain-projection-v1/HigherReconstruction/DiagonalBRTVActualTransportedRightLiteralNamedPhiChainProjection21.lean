import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantNamedReadValue21
import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedEndConstantReadIndex21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21

/-! Check the raw comparison chain used by the indexed reader after
the exact named-package transport, before evaluating cohomology.
This only compares the old data at the already recorded Z. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open DiagonalTower (Chain)
open DiagonalEnriched.NativeCoefficientTensor21
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralNamedPhiChainProjectionWitness21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj) :=
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let Q : Z2.Label F := Z.val
  let S := Z2.literalNativeCompletedEndConstantReadIndex21 (K:=K) Q
  let p₀ : NativeCoefficientTensorConstantReadIndexPackage21 S :=
    Eq.mpr (Z2.literalNativeCompletedEndConstantReadIndexPackage_eq21 (K:=K) Q)
      (actualTransportedRightLiteralConstantNamedReadValue21 (K:=K) hb Z)
  let Φ : Chain (nativeCoefficientTensor21 K (DiagonalTensor.forget S.sourceScalar S.source))
      (DiagonalTensor.forget S.targetScalar S.target) :=
    (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z).val
  PLift.up (show p₀.val = Φ from rfl)

#print axioms actualTransportedRightLiteralNamedPhiChainProjectionWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
