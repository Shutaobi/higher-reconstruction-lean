import D5ActualModuleSectionsVerticalCohOne

/-! The actual restriction of the degree-one cycle and boundary
spaces of the same sheaf-module arrows, before taking the quotient. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {I₀ I₁ I₂ : X.Modules} {V W : X.Opensᵒᵖ}

def nativeActualModuleVerticalKernelRestrict (d₁ : I₁ ⟶ I₂) (f : V ⟶ W) :
    LinearMap.ker (d₁.val.app V).hom →+ LinearMap.ker (d₁.val.app W).hom where
  toFun z := ⟨I₁.val.map f z.val, LinearMap.mem_ker.mpr (by
    calc
      d₁.val.app W (I₁.val.map f z.val) = I₂.val.map f (d₁.val.app V z.val) :=
        PresheafOfModules.naturality_apply d₁.val f z.val
      _ = I₂.val.map f 0 :=
        congrArg (fun w : I₂.val.obj V => I₂.val.map f w) (LinearMap.mem_ker.mp z.property)
      _ = 0 := (I₂.val.map f).hom.map_zero)⟩
  map_zero' := Subtype.ext (I₁.val.map f).hom.map_zero
  map_add' z z' := Subtype.ext ((I₁.val.map f).hom.map_add z.val z'.val)

theorem nativeActualModuleVerticalKernelRestrict_read (d₁ : I₁ ⟶ I₂) (f : V ⟶ W)
    (z : LinearMap.ker (d₁.val.app V).hom) :
    (nativeActualModuleVerticalKernelRestrict d₁ f z).val = I₁.val.map f z.val := rfl

theorem nativeActualModuleVerticalKernelRestrict_boundary
    (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) (f : V ⟶ W)
    (x : I₀.val.obj V) :
    nativeActualModuleVerticalKernelRestrict d₁ f
      (nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h x) =
        nativeActualModuleSectionsVerticalBoundary W d₀ d₁ h (I₀.val.map f x) := by
  apply Subtype.ext
  change I₁.val.map f (d₀.val.app V x) = d₀.val.app W (I₀.val.map f x)
  exact (PresheafOfModules.naturality_apply d₀.val f x).symm

#print axioms nativeActualModuleVerticalKernelRestrict
#print axioms nativeActualModuleVerticalKernelRestrict_read
#print axioms nativeActualModuleVerticalKernelRestrict_boundary
end HigherReconstruction.D5ActualAffine
end
