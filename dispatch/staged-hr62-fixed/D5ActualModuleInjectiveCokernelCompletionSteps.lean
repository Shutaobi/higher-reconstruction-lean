import D5ActualModuleInjectiveCokernelCompletion

/-! Every completed step has the literal mono and its cokernel.
This is categorical exactness before taking any sections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {E : X.Modules} [EnoughInjectives X.Modules]
variable (P : NativeActualModuleInjectiveCokernelColumn E)

theorem completionStage_isInjective (n : ℕ) : Injective (P.completionStage n).2.J :=
  (P.completionStage n).2.injective

theorem completionPresentation_comp_quotient (n : ℕ) :
    (P.completionStage n).2.f ≫ P.completionQuotient n = 0 := by
  rcases n with _ | _ | _ | n
  · exact cokernel.condition P.1.f
  · exact cokernel.condition P.2.1.f
  · exact cokernel.condition P.2.2.f
  · exact cokernel.condition (P.completionTail n).2.f

def completionCofork (n : ℕ) : CokernelCofork (P.completionStage n).2.f :=
  CokernelCofork.ofπ (P.completionQuotient n) (P.completionPresentation_comp_quotient n)

def completionCofork_isColimit (n : ℕ) : IsColimit (P.completionCofork n) := by
  rcases n with _ | _ | _ | n
  · exact cokernelIsCokernel P.1.f
  · exact cokernelIsCokernel P.2.1.f
  · exact cokernelIsCokernel P.2.2.f
  · exact cokernelIsCokernel (P.completionTail n).2.f

theorem completionQuotient_epi (n : ℕ) : Epi (P.completionQuotient n) :=
  epi_of_isColimit_cofork (P.completionCofork_isColimit n)

def completionPresentationKernel (n : ℕ) :
    IsLimit (KernelFork.ofι (P.completionStage n).2.f (P.completionPresentation_comp_quotient n)) := by
  letI : Mono (P.completionStage n).2.f := (P.completionStage n).2.mono
  exact Abelian.monoIsKernelOfCokernel (P.completionCofork n) (P.completionCofork_isColimit n)

#print axioms completionStage_isInjective
#print axioms completionCofork_isColimit
#print axioms completionQuotient_epi
#print axioms completionPresentationKernel
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
end
