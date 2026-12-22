import D5ActualMeetEndModuleSheaf
import D5ActualOriginalCechModuleExactKernelLift
import D5ActualOriginalCechModuleAugmentationMono

/-! The native sheaf-level witness for the original End coefficient.
It is the actual ordered bounded Čech system with verified aug/δ.
No assertion of exactness after global sections is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalEndSheafCech_nativeResolutionWitness (T : (literalSixChartScheme K).Modules) :
    let E := nativeActualMeetEndModuleSheaf T
    Mono (nativeD5OriginalCechModuleAugmentation K E) ∧
      (let S := nativeD5OriginalCechAugmentedShortComplex K E
       Epi (kernel.lift S.g S.f S.zero)) ∧
      ∀ n : ℕ, let S := nativeD5OriginalCechPositiveShortComplex K E n
        Epi (kernel.lift S.g S.f S.zero) := by
  let E := nativeActualMeetEndModuleSheaf T
  exact ⟨nativeD5OriginalCechModuleAugmentation_mono K E,
    nativeD5OriginalCechAugmentedShortComplex_epi_kernelLift K E,
    fun n => nativeD5OriginalCechPositiveShortComplex_epi_kernelLift K E n⟩

#print axioms nativeD5OriginalEndSheafCech_nativeResolutionWitness
end HigherReconstruction.D5ActualAffine
end
