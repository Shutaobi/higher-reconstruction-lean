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

private theorem verticalClass_mkSurjective {I₀ I₁ I₂ : X.Modules}
    (V : X.Opensᵒᵖ) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) :
    Function.Surjective (nativeActualModuleSectionsVerticalClass V d₀ d₁ h) := by
  let B := nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h
  exact Submodule.Quotient.mk_surjective (LinearMap.range B)

theorem firstCokernelVerticalNegativeClass_surjective :
    Function.Surjective (P.firstCokernelVerticalNegativeClass V) := by
  let Q := ((cokernel P.1.f).val.obj V : Type u)
  let Z := LinearMap.ker (P.d₁.val.app V).hom
  let H := NativeActualModuleSectionsVerticalCohOne V P.d₀ P.d₁ P.d₀_comp_d₁_zero
  let neg : Q → Q := fun z : (cokernel P.1.f).val.obj V => -z
  let into : Q → Z := P.firstCokernelSectionsIntoKernel V
  let cls : Z → H := nativeActualModuleSectionsVerticalClass V P.d₀ P.d₁ P.d₀_comp_d₁_zero
  have hneg : Function.Surjective neg :=
    fun z => ⟨neg z, neg_neg (show (cokernel P.1.f).val.obj V from z)⟩
  have hinto : Function.Surjective into := (P.firstCokernelSectionsIntoKernel_bijective V).2
  have hcls : Function.Surjective cls := verticalClass_mkSurjective V P.d₀ P.d₁ P.d₀_comp_d₁_zero
  change Function.Surjective (cls ∘ (into ∘ neg))
  exact hcls.comp (hinto.comp hneg)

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
