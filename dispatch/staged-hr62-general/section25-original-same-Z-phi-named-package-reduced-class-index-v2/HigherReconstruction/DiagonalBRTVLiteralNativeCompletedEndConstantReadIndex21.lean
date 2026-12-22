import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorConstantReadIndex21
import HigherReconstruction.DiagonalBRTVLiteralNativeEndZeroLinear21

/-! The six entries are those of the checked 9665 diagonal type itself.
Check the two input-type identifications before calling any cohomology
reader. The signed target is unchanged from the actual 9217 map. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian
open Characteristic.Upper (H)
open DiagonalClasses (cycles)
open DiagonalEnriched.NativeCoefficientTensor21
universe u
variable {k K I : Type u} [Field k] [Field K] [Algebra k K] {F : P k I}
local notation "A₀" => P k I
local notation "B₀" => P K I

def literalNativeCompletedEndConstantReadIndex21 (Q : Label F) :
    letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
    NativeCoefficientTensorConstantReadIndex21 k K A₀ B₀ :=
  letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
  let φ := algebraMap k A₀
  let ψ := algebraMap K B₀
  let Q₁ := literalEntryCoeffLabel21 (algebraMap A₀ B₀) Q
  { sourceScalar := φ
    targetScalar := ψ
    source := literalNativeScalarEnd21 Q
    target := H (castProbe Q₁) (castProbe Q₁)
    comparison := literalNativeHomCoefficientTensorChain21 φ ψ Q Q
    constant := originalCompletedConstantSeries21 K I }

theorem literalNativeCompletedEndConstantReadIndexPackage_eq21 (Q : Label F) :
    letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
    NativeCoefficientTensorConstantReadIndexPackage21
        (literalNativeCompletedEndConstantReadIndex21 (K:=K) Q) =
      literalNativeCompletedConstantTensorReadType21 (K:=K) Q Q := rfl

theorem literalNativeCompletedEndConstantReadIndexCycles_eq21 (Q : Label F) (j : ℤ) :
    letI : Algebra A₀ B₀ := originalCompletedCoefficientAlgebra21 k K I
    cycles (literalNativeCompletedEndConstantReadIndex21 (K:=K) Q).source j =
      cycles (literalNativeScalarEnd21 Q) j := rfl

#print axioms literalNativeCompletedEndConstantReadIndex21
#print axioms literalNativeCompletedEndConstantReadIndexPackage_eq21
#print axioms literalNativeCompletedEndConstantReadIndexCycles_eq21
end HigherReconstruction.PointRecovery.Morita.Z2
end
