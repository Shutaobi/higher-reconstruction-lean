import D5ActualModuleKernelAffineQCV2
import D5ActualFunctionalFiniteSourceAffineQCV2
import D5ActualOriginalOldSameUSourceBundleAffineQC

/-! Quasi-coherence of the literal VdB finite-evaluation kernel for
the same old chosen U. This discharges the native affine-principal
input, not the named degree-two vanishing or Čech comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUVdBFiniteEval_kernel_affineQC
    (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (W : (independentOldRawScheme K).Opens) (_ : x ∈ W) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U W (Fin n))) :
    nativeActualAffineQC (literalSixChartScheme K)
      (kernel (nativeActualFunctionalFiniteEvaluation p)) :=
  nativeActualAffineQC_kernel (nativeActualFunctionalFiniteEvaluation p)
    (nativeActualFunctionalFiniteSource_affineQC (r := r)
      (nativeD5OriginalOldSameU_affineQC_of_oldMeetRetracts K U localRetracts))
    (nativeD5OriginalChosenEndAffineQC_of_oldMeetRetracts K U localRetracts)

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_kernel_affineQC
end HigherReconstruction.D5ActualAffine
end
