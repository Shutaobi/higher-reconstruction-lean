import D5ActualInjectiveColumnFirstCokernelBoundary

/-! Reindex the same actual injective column by starting at its first
cokernel. This does not apply a derived shift or change any sign.
The verified first-cokernel section lemmas now read degree two of
the original column, with the literal next presentation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} {E : X.Modules}

namespace NativeActualModuleInjectiveCokernelColumn
variable (P : NativeActualModuleInjectiveCokernelColumn E)
variable (next : InjectivePresentation (cokernel P.2.2.f))

abbrev secondCokernelTail : NativeActualModuleInjectiveCokernelColumn (cokernel P.1.f) :=
  ⟨P.2.1, P.2.2, next⟩

theorem secondCokernelTail_differentials :
    (P.secondCokernelTail next).d₀ = P.d₁ ∧
    (P.secondCokernelTail next).d₁ = cokernel.π P.2.2.f ≫ next.f :=
  ⟨rfl, rfl⟩

theorem secondCokernelTail_negativeSection_read
    (V : X.Opensᵒᵖ) (z : (cokernel P.2.1.f).val.obj V) :
    ((P.secondCokernelTail next).firstCokernelSectionsIntoKernel V (-z)).val =
      -(P.2.2.f.val.app V z) :=
  (P.secondCokernelTail next).firstCokernelSectionsIntoKernel_negative_read V z

theorem secondCokernelTail_verticalNegativeClass_eq_iff
    (V : X.Opensᵒᵖ) (z z' : (cokernel P.2.1.f).val.obj V) :
    (P.secondCokernelTail next).firstCokernelVerticalNegativeClass V z =
      (P.secondCokernelTail next).firstCokernelVerticalNegativeClass V z' ↔
    ∃ s : P.2.1.J.val.obj V, (cokernel.π P.2.1.f).val.app V s = z' - z :=
  (P.secondCokernelTail next).firstCokernelVerticalNegativeClass_eq_iff V z z'

#print axioms secondCokernelTail_differentials
#print axioms secondCokernelTail_negativeSection_read
#print axioms secondCokernelTail_verticalNegativeClass_eq_iff
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
