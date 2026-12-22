import D5ActualFunctionalFiniteEvaluationEpiOfSpecBasis

/-! The literal evaluation kernel and cokernel certificates on the
same T^n → End(T). Neither cohomological dimension nor native
derived sections are used to identify these ordinary arrows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}} {T : X.Modules} {n : ℕ}
variable (p : Fin n → (T ⟶ nativeStructureModule X))

def nativeActualFunctionalFiniteEvaluationKernelFork :
    KernelFork (nativeActualFunctionalFiniteEvaluation p) :=
  KernelFork.ofι (kernel.ι (nativeActualFunctionalFiniteEvaluation p))
    (kernel.condition (nativeActualFunctionalFiniteEvaluation p))

def nativeActualFunctionalFiniteEvaluationKernelFork_isLimit :
    IsLimit (nativeActualFunctionalFiniteEvaluationKernelFork p) :=
  kernelIsKernel (nativeActualFunctionalFiniteEvaluation p)

def nativeActualFunctionalFiniteEvaluationCokernel_isColimit
    (basis : ∀ (V : X.Opens) (x : X), x ∈ V →
      ∃ D : NativeActualFunctionalFiniteEvalSpecWindow p, x ∈ D.opens ∧ D.opens ≤ V) :
    IsColimit (CokernelCofork.ofπ (nativeActualFunctionalFiniteEvaluation p)
      (kernel.condition (nativeActualFunctionalFiniteEvaluation p))) := by
  letI : Epi (nativeActualFunctionalFiniteEvaluation p) :=
    nativeActualFunctionalFiniteEvaluation_epi_of_specBasis p basis
  exact Abelian.epiIsCokernelOfKernel (nativeActualFunctionalFiniteEvaluationKernelFork p)
    (nativeActualFunctionalFiniteEvaluationKernelFork_isLimit p)

#print axioms nativeActualFunctionalFiniteEvaluationKernelFork_isLimit
#print axioms nativeActualFunctionalFiniteEvaluationCokernel_isColimit
end HigherReconstruction.D5ActualAffine
end
