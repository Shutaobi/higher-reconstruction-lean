import D5ActualInjectiveColumnFirstCokernelBoundary

/-! The same first-section quotient is surjective exactly when its
literal degree-one vertical quotient is zero. No vanishing is assumed
or asserted by this equivalence. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u
variable {X : Scheme.{u}} {E : X.Modules}
variable (P : NativeActualModuleInjectiveCokernelColumn E) (V : X.Opensᵒᵖ)

theorem firstCokernelVerticalNegativeClass_surjective :
    Function.Surjective (P.firstCokernelVerticalNegativeClass V) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro w
  obtain ⟨z, hz⟩ := (P.firstCokernelSectionsIntoKernel_bijective V).2 w
  refine ⟨-z, ?_⟩
  change nativeActualModuleSectionsVerticalClass V P.d₀ P.d₁ P.d₀_comp_d₁_zero
      (P.firstCokernelSectionsIntoKernel V (-(-z))) =
    nativeActualModuleSectionsVerticalClass V P.d₀ P.d₁ P.d₀_comp_d₁_zero w
  rw [neg_neg, hz]

theorem firstCokernelVerticalCohSubsingleton_of_sectionsSurjective
    (hq : Function.Surjective (fun x : P.1.J.val.obj V => (cokernel.π P.1.f).val.app V x)) :
    Subsingleton (NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero) := by
  refine ⟨fun y y' => ?_⟩
  obtain ⟨z, rfl⟩ := P.firstCokernelVerticalNegativeClass_surjective V y
  obtain ⟨z', rfl⟩ := P.firstCokernelVerticalNegativeClass_surjective V y'
  exact (P.firstCokernelVerticalNegativeClass_eq_iff V z z').2 (hq (z' - z))

theorem firstCokernelVerticalCoh_subsingleton_iff_sectionQuotientSurjective :
    Subsingleton (NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero) ↔
      Function.Surjective (fun x : P.1.J.val.obj V => (cokernel.π P.1.f).val.app V x) :=
  ⟨P.firstCokernelSections_surjective_of_verticalCohSubsingleton V,
    P.firstCokernelVerticalCohSubsingleton_of_sectionsSurjective V⟩

#print axioms firstCokernelVerticalNegativeClass_surjective
#print axioms firstCokernelVerticalCohSubsingleton_of_sectionsSurjective
#print axioms firstCokernelVerticalCoh_subsingleton_iff_sectionQuotientSurjective
end HigherReconstruction.D5ActualAffine.NativeActualModuleInjectiveCokernelColumn
end
