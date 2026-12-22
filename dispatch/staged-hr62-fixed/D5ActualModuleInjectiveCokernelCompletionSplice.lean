import D5ActualModuleInjectiveCokernelCompletionSteps

/-! Splice the actual consecutive quotient presentations: the
augmentation is the kernel at degree zero, and every subsequent
kernel is the same mono through which the preceding arrow factors. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E : X.Modules} [EnoughInjectives X.Modules]
variable (P : NativeActualModuleInjectiveCokernelColumn E)

theorem completionPresentation_comp_d (n : ℕ) :
    (P.completionStage n).2.f ≫ P.completionDifferential n = 0 := by
  rw [completionDifferential, ← Category.assoc, completionPresentation_comp_quotient, zero_comp]

theorem completionDifferential_square (n : ℕ) :
    P.completionDifferential n ≫ P.completionDifferential (n + 1) = 0 := by
  calc
    _ = P.completionQuotient n ≫ ((P.completionStage (n + 1)).2.f ≫
        P.completionDifferential (n + 1)) := Category.assoc _ _ _
    _ = 0 := by rw [P.completionPresentation_comp_d (n + 1), comp_zero]

def completionPresentationKernelOnDifferential (n : ℕ) :
    IsLimit (KernelFork.ofι (P.completionStage n).2.f (P.completionPresentation_comp_d n)) := by
  letI : Mono (P.completionStage (n + 1)).2.f := (P.completionStage (n + 1)).2.mono
  exact isKernelCompMono (P.completionPresentationKernel n)
    (P.completionStage (n + 1)).2.f (h := P.completionDifferential n) rfl

def completionAugmentationKernel :
    IsLimit (KernelFork.ofι P.1.f P.comp_d₀_zero) :=
  P.completionPresentationKernelOnDifferential 0

#print axioms completionPresentation_comp_d
#print axioms completionDifferential_square
#print axioms completionPresentationKernelOnDifferential
#print axioms completionAugmentationKernel
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
end
