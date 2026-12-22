import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedConstantReadType21
import HigherReconstruction.DiagonalBRTVLiteralNativeEndZeroLinear21
import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureClassReadPackage21

/-! Feed a local value of the already checked diagonal read type to
the existing exact pure-class reader. Keep the package typed locally;
do not elaborate the recorded hull object or an equality of classes
in the header. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open DiagonalClasses (cycles)
open DiagonalEnriched.NativeCoefficientTensor21
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def literalNativeCompletedEndNamedReducedClassWitness21
    (Q : Label F) (p : literalNativeCompletedConstantTensorReadType21 (K:=K) Q Q)
    (j : ℤ) (c : K) (z : cycles (literalNativeScalarEnd21 Q) j) :=
  letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let D := literalNativeScalarEnd21 Q
  let J := literalNativeHomCoefficientTensorChain21 φ ψ Q Q
  let c₀ : K → B₀ := originalCompletedConstantSeries21 K I
  let p₀ : NativeCoefficientTensorExactConstantPackage21 (A:=A₀) (B:=B₀) φ ψ D _ J c₀ := p
  nativeCoefficientTensorPureReducedClassWitnessOfReadPackage21
    (A:=A₀) (B:=B₀) φ ψ D _ J c₀ p₀ j c z

#print axioms literalNativeCompletedEndNamedReducedClassWitness21
end HigherReconstruction.PointRecovery.Morita.Z2
end
