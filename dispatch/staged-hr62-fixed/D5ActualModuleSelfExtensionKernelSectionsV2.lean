import D5ActualModuleSelfExtension
import D5ActualModuleKernelSectionPreimage

/-! The literal inclusion of an ordinary self-extension is the
kernel on sections of each open. Evaluation preserves the actual
equalizer; no epimorphism on global sections or splitting is used.
In particular this applies to the already reflected old extension. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u

variable {X : Scheme.{u}} {U : X.Modules}

theorem section_kernel_iff (S : NativeActualModuleSelfExtension U)
    (V : X.Opensᵒᵖ) (z : chartSections V.unop S.middle) :
    S.quotient.val.app V z = 0 ↔
      ∃ x : chartSections V.unop U, S.inclusion.val.app V x = z := by
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := nativeActualModuleKernel_sectionPreimage S.quotient V z hz
    obtain ⟨l, hl, _⟩ := S.kernel (CategoryTheory.Limits.kernel S.quotient) (CategoryTheory.Limits.kernel.ι S.quotient)
      (CategoryTheory.Limits.kernel.condition S.quotient)
    refine ⟨l.val.app V y, ?_⟩
    exact (congrArg (fun f : CategoryTheory.Limits.kernel S.quotient ⟶ S.middle => f.val.app V y) hl).trans hy
  · rintro ⟨x, rfl⟩
    exact congrArg (fun f : U ⟶ U => f.val.app V x) S.comp_zero

#print axioms section_kernel_iff
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
