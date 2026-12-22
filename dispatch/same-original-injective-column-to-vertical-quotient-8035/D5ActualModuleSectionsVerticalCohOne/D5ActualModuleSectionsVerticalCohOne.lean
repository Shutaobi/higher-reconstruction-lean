import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The ordinary degree-one vertical quotient of sections for actual
scheme module-sheaf arrows. For a given injective resolution these are
the literal column operands of Stacks [08C1]. We do not construct an
injective resolution or identify this quotient with derived sections. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {I₀ I₁ I₂ : X.Modules}

theorem nativeActualModuleSectionsVerticalComp_zero
    (V : X.Opensᵒᵖ) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0)
    (x : I₀.val.obj V) : d₁.val.app V (d₀.val.app V x) = 0 :=
  congrArg (fun f : I₀ ⟶ I₂ => f.val.app V x) h

def nativeActualModuleSectionsVerticalBoundary
    (V : X.Opensᵒᵖ) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) :
    (I₀.val.obj V : Type u) →ₗ[↑(X.ringCatSheaf.val.obj V)] LinearMap.ker (d₁.val.app V).hom :=
  LinearMap.codRestrict (LinearMap.ker (d₁.val.app V).hom) (d₀.val.app V).hom
    (fun x => LinearMap.mem_ker.mpr (nativeActualModuleSectionsVerticalComp_zero V d₀ d₁ h x))

abbrev NativeActualModuleSectionsVerticalCohOne
    (V : X.Opensᵒᵖ) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0) :
    Type u :=
  Quotient (Submodule.quotientRel (LinearMap.range (nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h)))

def nativeActualModuleSectionsVerticalClass
    (V : X.Opensᵒᵖ) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0)
    (z : LinearMap.ker (d₁.val.app V).hom) :
    NativeActualModuleSectionsVerticalCohOne V d₀ d₁ h :=
  Submodule.Quotient.mk
    (p := LinearMap.range (nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h)) z

theorem nativeActualModuleSectionsVerticalClass_eq_of_boundary
    (V : X.Opensᵒᵖ) (d₀ : I₀ ⟶ I₁) (d₁ : I₁ ⟶ I₂) (h : d₀ ≫ d₁ = 0)
    (z z' : LinearMap.ker (d₁.val.app V).hom)
    (x : I₀.val.obj V) (hx : z - z' = nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h x) :
    nativeActualModuleSectionsVerticalClass V d₀ d₁ h z =
      nativeActualModuleSectionsVerticalClass V d₀ d₁ h z' :=
  (Submodule.Quotient.eq
    (LinearMap.range (nativeActualModuleSectionsVerticalBoundary V d₀ d₁ h))).2 ⟨x, hx.symm⟩

#print axioms nativeActualModuleSectionsVerticalBoundary
#print axioms nativeActualModuleSectionsVerticalClass_eq_of_boundary
end HigherReconstruction.D5ActualAffine
end
