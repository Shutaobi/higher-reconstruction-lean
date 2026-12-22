import D5ActualOriginalSameUExtOrdinaryExactSequence
import Mathlib.Algebra.Homology.ShortComplex.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.Basic

/-! The underlying native sheaf sequence has the literal short
complex, kernel and cokernel, without any choice of a global section
of the quotient. Nothing in this file changes to a derived category. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} {U : X.Modules}

def asShortComplex (S : NativeActualModuleSelfExtension U) : ShortComplex X.Modules :=
  ShortComplex.mk S.inclusion S.quotient S.comp_zero

theorem asShortComplex_f (S : NativeActualModuleSelfExtension U) :
    S.asShortComplex.f = S.inclusion := rfl

theorem asShortComplex_g (S : NativeActualModuleSelfExtension U) :
    S.asShortComplex.g = S.quotient := rfl

def kernelForkIsLimit (S : NativeActualModuleSelfExtension U) :
    IsLimit (KernelFork.ofι S.inclusion S.comp_zero) := by
  letI : Mono S.inclusion := S.mono_inclusion
  refine KernelFork.IsLimit.ofι' S.inclusion S.comp_zero ?_
  intro A f hf
  let h := (S.kernel A f hf).exists
  exact ⟨h.choose, h.choose_spec⟩

def cokernelCoforkIsColimit (S : NativeActualModuleSelfExtension U) :
    IsColimit (CokernelCofork.ofπ S.quotient S.comp_zero) := by
  letI : Epi S.quotient := S.epi_quotient
  exact Abelian.epiIsCokernelOfKernel (KernelFork.ofι S.inclusion S.comp_zero)
    S.kernelForkIsLimit

#print axioms asShortComplex_f
#print axioms asShortComplex_g
#print axioms kernelForkIsLimit
#print axioms cokernelCoforkIsColimit
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
