import D5ActualFunctionalFiniteEvaluationMorphism
import D5ActualOriginalChosenMeetRetractsStacksInput
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.Basic

/-! The ordinary finite evaluation sequence on the same actual old U
transported to T₀. Given the genuine epi, this records both universal
properties of the literal kernel and cokernel. No top-section split
or positive cohomology statement is imported. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

variable (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))

def nativeD5OriginalOldSameUVdBFiniteEvalShortComplex :
    ShortComplex (literalSixChartScheme K).Modules :=
  ShortComplex.mk (kernel.ι (nativeActualFunctionalFiniteEvaluation p))
    (nativeActualFunctionalFiniteEvaluation p) (kernel.condition _)

def nativeD5OriginalOldSameUVdBFiniteEvalShortComplex_kernel :
    let S := nativeD5OriginalOldSameUVdBFiniteEvalShortComplex K U p
    IsLimit (KernelFork.ofι S.f S.zero) :=
  kernelIsKernel (nativeActualFunctionalFiniteEvaluation p)

def nativeD5OriginalOldSameUVdBFiniteEvalShortComplex_cokernel
    (epi : Epi (nativeActualFunctionalFiniteEvaluation p)) :
    let S := nativeD5OriginalOldSameUVdBFiniteEvalShortComplex K U p
    IsColimit (CokernelCofork.ofπ S.g S.zero) := by
  let S := nativeD5OriginalOldSameUVdBFiniteEvalShortComplex K U p
  letI : Epi S.g := epi
  exact Abelian.epiIsCokernelOfKernel (KernelFork.ofι S.f S.zero)
    (nativeD5OriginalOldSameUVdBFiniteEvalShortComplex_kernel K U p)

#print axioms nativeD5OriginalOldSameUVdBFiniteEvalShortComplex
#print axioms nativeD5OriginalOldSameUVdBFiniteEvalShortComplex_kernel
#print axioms nativeD5OriginalOldSameUVdBFiniteEvalShortComplex_cokernel
end HigherReconstruction.D5ActualAffine
end
