import D5ActualModuleInjectiveCokernelCompletionSplice
import D5ActualModuleSectionsVerticalCohOne

/-! Degree one of the actual completed column uses the original
section kernel and quotient, with the same representatives. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {E : X.Modules} [EnoughInjectives X.Modules]
variable (P : NativeActualModuleInjectiveCokernelColumn E) (V : X.Opensᵒᵖ)

theorem completionDegreeOneQuotient_eq :
    NativeActualModuleSectionsVerticalCohOne V (P.completionDifferential 0) (P.completionDifferential 1)
      (P.completionDifferential_square 0) =
    NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero := rfl

theorem completionDegreeOneClass_read (z : LinearMap.ker (P.d₁.val.app V).hom) :
    nativeActualModuleSectionsVerticalClass V (P.completionDifferential 0) (P.completionDifferential 1)
        (P.completionDifferential_square 0) z =
      nativeActualModuleSectionsVerticalClass V P.d₀ P.d₁ P.d₀_comp_d₁_zero z := rfl

#print axioms completionDegreeOneQuotient_eq
#print axioms completionDegreeOneClass_read
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
end
