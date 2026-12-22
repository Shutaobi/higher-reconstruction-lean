import HigherReconstruction.DiagonalBRTVLiteralNativeCompletedConstantReadType21
import HigherReconstruction.DiagonalBRTVNativeCoefficientTensorPureClassReadPackage21

/-! Keep the existing six arguments of 9625 as projections of one
typed index. Its result type is named while the arguments are still
abstract. No new cochain or map is defined by this bookkeeping. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cycles)
universe u

structure NativeCoefficientTensorConstantReadIndex21
    (k K A B : Type u) [Field k] [Field K] [CommRing A] [CommRing B] [Algebra A B] where
  sourceScalar : k →+* A
  targetScalar : K →+* B
  source : Cochain.{u,u} A
  target : Cochain.{u,u} B
  comparison : Chain (nativeCoefficientTensor21 B source) target
  constant : K → B

variable {k K A B : Type u} [Field k] [Field K] [Algebra k K]
  [CommRing A] [CommRing B] [Algebra A B]

abbrev NativeCoefficientTensorConstantReadIndexPackage21
    (S : NativeCoefficientTensorConstantReadIndex21 k K A B) : Type u :=
  NativeCoefficientTensorExactConstantPackage21
    S.sourceScalar S.targetScalar S.source S.target S.comparison S.constant

private def nativeConstantReadHolderType21 {M : Type} (_ : M) : Type := M

def NativeCoefficientTensorConstantReadIndexResult21
    (S : NativeCoefficientTensorConstantReadIndex21 k K A B)
    (p : NativeCoefficientTensorConstantReadIndexPackage21 S)
    (j : ℤ) (c : K) (z : cycles S.source j) : Type :=
  nativeConstantReadHolderType21
    (nativeCoefficientTensorPureReducedClassWitnessOfReadPackage21
      S.sourceScalar S.targetScalar S.source S.target S.comparison S.constant p j c z)

def nativeCoefficientTensorConstantReadIndexWitness21
    (S : NativeCoefficientTensorConstantReadIndex21 k K A B)
    (p : NativeCoefficientTensorConstantReadIndexPackage21 S)
    (j : ℤ) (c : K) (z : cycles S.source j) :
    NativeCoefficientTensorConstantReadIndexResult21 S p j c z :=
  nativeCoefficientTensorPureReducedClassWitnessOfReadPackage21
    S.sourceScalar S.targetScalar S.source S.target S.comparison S.constant p j c z

#print axioms NativeCoefficientTensorConstantReadIndex21
#print axioms NativeCoefficientTensorConstantReadIndexPackage21
#print axioms NativeCoefficientTensorConstantReadIndexResult21
#print axioms nativeCoefficientTensorConstantReadIndexWitness21
end HigherReconstruction.DiagonalEnriched.NativeCoefficientTensor21
end
