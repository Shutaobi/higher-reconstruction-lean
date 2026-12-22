import D5ActualModuleVerticalCohOneRestriction
import D5ActualInjectiveColumnFirstCokernelBoundary

/-! The chosen injective column reads its first quotient and signed
degree-one class through the actual restriction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E : X.Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E) {V W : X.Opensᵒᵖ}

theorem firstCokernelSectionQuotient_restrict (f : V ⟶ W) (x : P.1.J.val.obj V) :
    (cokernel.π P.1.f).val.app W (P.1.J.val.map f x) =
      (cokernel P.1.f).val.map f ((cokernel.π P.1.f).val.app V x) :=
  PresheafOfModules.naturality_apply (cokernel.π P.1.f).val f x

theorem firstCokernelSectionsIntoKernel_restrict (f : V ⟶ W)
    (z : (cokernel P.1.f).val.obj V) :
    nativeActualModuleVerticalKernelRestrict P.d₁ f (P.firstCokernelSectionsIntoKernel V z) =
      P.firstCokernelSectionsIntoKernel W ((cokernel P.1.f).val.map f z) := by
  apply Subtype.ext
  change P.2.1.J.val.map f (P.2.1.f.val.app V z) =
    P.2.1.f.val.app W ((cokernel P.1.f).val.map f z)
  exact (PresheafOfModules.naturality_apply P.2.1.f.val f z).symm

theorem firstCokernelVerticalNegativeClass_restrict (f : V ⟶ W)
    (z : (cokernel P.1.f).val.obj V) :
    nativeActualModuleVerticalCohOneRestrict P.d₀ P.d₁ P.d₀_comp_d₁_zero f
        (P.firstCokernelVerticalNegativeClass V z) =
      P.firstCokernelVerticalNegativeClass W ((cokernel P.1.f).val.map f z) := by
  let C := nativeActualModuleSectionsVerticalClass W P.d₀ P.d₁ P.d₀_comp_d₁_zero
  calc
    _ = C (nativeActualModuleVerticalKernelRestrict P.d₁ f (P.firstCokernelSectionsIntoKernel V (-z))) :=
      nativeActualModuleVerticalCohOneRestrict_class P.d₀ P.d₁ P.d₀_comp_d₁_zero f
        (P.firstCokernelSectionsIntoKernel V (-z))
    _ = C (P.firstCokernelSectionsIntoKernel W ((cokernel P.1.f).val.map f (-z))) :=
      congrArg C (P.firstCokernelSectionsIntoKernel_restrict f (-z))
    _ = _ := congrArg (fun a : (cokernel P.1.f).val.obj W => C (P.firstCokernelSectionsIntoKernel W a))
      (((cokernel P.1.f).val.map f).hom.map_neg z)

#print axioms firstCokernelSectionQuotient_restrict
#print axioms firstCokernelSectionsIntoKernel_restrict
#print axioms firstCokernelVerticalNegativeClass_restrict
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
end
