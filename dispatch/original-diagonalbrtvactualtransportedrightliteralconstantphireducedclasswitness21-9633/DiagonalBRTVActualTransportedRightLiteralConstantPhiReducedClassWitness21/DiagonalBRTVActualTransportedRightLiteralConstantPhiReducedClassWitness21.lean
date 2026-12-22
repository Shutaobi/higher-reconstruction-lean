import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureClassReadPackage21
import HigherReconstruction.DiagonalBRTVActualTransportedRightLiteralConstantCoefficientChain21

/-! The actual pure class proof from the literal 9241 package itself.
The result type is inferred through the package-reader; no proof of
a new equality of cochains or of a jet/flat comparison is involved. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
open Characteristic.Upper (H)
open DiagonalClasses (cycles)
open DiagonalEnriched.NativeCoefficientTensor21
open SYStalk.OmegaCup31
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] [Fintype I]
  {F : P k I} {b : I → P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def actualTransportedRightLiteralConstantPhiReducedClassWitness21
    (hb : Splits F b)
    (Z : ((ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)).Obj)
    (j : ℤ) (c : K) (z : cycles (Z2.literalNativeScalarEnd21 Z.val) j) :=
  letI : Algebra A₀ B₀ := Z2.originalCompletedCoefficientAlgebra21 k K I
  let D := Z2.literalNativeScalarEnd21 Z.val
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let Q₁ := Z2.literalEntryCoeffLabel21 (algebraMap A₀ B₀) Z.val
  let E := H (Z2.castProbe Q₁) (Z2.castProbe Q₁)
  let J := Z2.literalNativeHomCoefficientTensorChain21 φ ψ Z.val Z.val
  let C₀ : K → B₀ := fun a => MvPowerSeries.C a
  nativeCoefficientTensorPureReducedClassWitnessOfReadPackage21 φ ψ D E J C₀
    (actualTransportedRightLiteralConstantCoefficientChain21 (K:=K) hb Z) j c z

#print axioms actualTransportedRightLiteralConstantPhiReducedClassWitness21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
