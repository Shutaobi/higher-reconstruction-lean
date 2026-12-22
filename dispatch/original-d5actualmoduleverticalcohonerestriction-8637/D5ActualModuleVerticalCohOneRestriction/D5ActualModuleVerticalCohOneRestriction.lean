import D5ActualModuleVerticalKernelRestriction

/-! The actual restriction function on the same vertical section
cohomology quotient. The relation is preserved by restricting the
actual boundary primitive, not by replacing either quotient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {I₀ I₁ I₂ : X.Modules} {V W : X.Opensᵒᵖ}

theorem nativeActualModuleVerticalCohOneRestrict_respects
    (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) (f : V ⟶ W)
    (z z' : LinearMap.ker (d₁.val.app V).hom)
    (he : nativeActualModuleSectionsVerticalClass V d₀ d₁ h z =
      nativeActualModuleSectionsVerticalClass V d₀ d₁ h z') :
    nativeActualModuleSectionsVerticalClass W d₀ d₁ h (nativeActualModuleVerticalKernelRestrict d₁ f z) =
      nativeActualModuleSectionsVerticalClass W d₀ d₁ h
        (nativeActualModuleVerticalKernelRestrict d₁ f z') := by
  let B := nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h
  let L := nativeActualModuleVerticalKernelRestrict d₁ f
  have hz : z - z' ∈ LinearMap.range B := (Submodule.Quotient.eq (LinearMap.range B)).1 he
  obtain ⟨x, hx⟩ := hz
  apply nativeActualModuleSectionsVerticalClass_eq_of_boundary W d₀ d₁ h _ _ (I₀.val.map f x)
  calc
    L z - L z' = L (z - z') := (map_sub L z z').symm
    _ = L (B x) := congrArg (fun y => L y) hx.symm
    _ = _ := nativeActualModuleVerticalKernelRestrict_boundary d₀ d₁ h f x

def nativeActualModuleVerticalCohOneRestrict
    (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) (f : V ⟶ W) :
    NativeActualModuleSectionsVerticalCohOne V d₀ d₁ h →
      NativeActualModuleSectionsVerticalCohOne W d₀ d₁ h :=
  Quotient.lift
    (fun z => nativeActualModuleSectionsVerticalClass W d₀ d₁ h
      (nativeActualModuleVerticalKernelRestrict d₁ f z))
    (fun _ _ hz => nativeActualModuleVerticalCohOneRestrict_respects d₀ d₁ h f _ _ (Quotient.sound hz))

theorem nativeActualModuleVerticalCohOneRestrict_class
    (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) (f : V ⟶ W)
    (z : LinearMap.ker (d₁.val.app V).hom) :
    nativeActualModuleVerticalCohOneRestrict d₀ d₁ h f
        (nativeActualModuleSectionsVerticalClass V d₀ d₁ h z) =
      nativeActualModuleSectionsVerticalClass W d₀ d₁ h
        (nativeActualModuleVerticalKernelRestrict d₁ f z) := rfl

#print axioms nativeActualModuleVerticalCohOneRestrict_respects
#print axioms nativeActualModuleVerticalCohOneRestrict
#print axioms nativeActualModuleVerticalCohOneRestrict_class
end HigherReconstruction.D5ActualAffine
end
