import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedEndConstantReadIndex21

/-! Use the two exact input-type equalities, then the abstract 9625
reader. No native scalar or quotient type is reassembled here. -/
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
  let S := literalNativeCompletedEndConstantReadIndex21 (K:=K) Q
  let p₀ : NativeCoefficientTensorConstantReadIndexPackage21 S :=
    Eq.mpr (literalNativeCompletedEndConstantReadIndexPackage_eq21 (K:=K) Q) p
  let hCarrier : (↥(cycles S.source j) : Type u) =
      (↥(cycles (literalNativeScalarEnd21 Q) j) : Type u) :=
    congrArg (fun U : Submodule A₀ (S.source.X j) => (↥U : Type u))
      (literalNativeCompletedEndConstantReadIndexCycles_eq21 (K:=K) Q j)
  let z₀ : cycles S.source j := Eq.mpr hCarrier z
  nativeCoefficientTensorConstantReadIndexWitness21 S p₀ j c z₀

#print axioms literalNativeCompletedEndNamedReducedClassWitness21
end HigherReconstruction.PointRecovery.Morita.Z2
end
