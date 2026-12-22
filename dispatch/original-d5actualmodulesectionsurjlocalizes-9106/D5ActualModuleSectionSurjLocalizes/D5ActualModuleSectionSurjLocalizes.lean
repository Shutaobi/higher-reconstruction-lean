import D5ActualSchemeAffineQCFullSubcategory
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! Surjectivity of the actual evaluation map on a singleton affine
propagates to its true principal restrictions. The naturality
square identifies the smaller section map with localization of
the larger one, not a substitute arrow. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

private theorem actualLocalizedMap_surj_of_read
    {R A A' B B' : Type*} [CommSemiring R]
    [AddCommMonoid A] [AddCommMonoid A'] [AddCommMonoid B] [AddCommMonoid B']
    [Module R A] [Module R A'] [Module R B] [Module R B']
    (p : Submonoid R) (rA : A →ₗ[R] A') (rB : B →ₗ[R] B')
    [IsLocalizedModule p rA] [IsLocalizedModule p rB]
    (q : A →ₗ[R] B) (q' : A' →ₗ[R] B')
    (read : q'.comp rA = rB.comp q) (onto : Function.Surjective q) :
    Function.Surjective q' := by
  have eq : IsLocalizedModule.map p rA rB q = q' :=
    IsLocalizedModule.linearMap_ext p rA rB ((IsLocalizedModule.map_comp p rA rB q).trans read.symm)
  exact eq ▸ IsLocalizedModule.map_surjective p rA rB q onto

variable {X : Scheme.{u}} {M N : X.Modules}

theorem nativeActualModule_sectionSurj_of_localizingSections
    (g : M ⟶ N) (W V : X.Opens) (h : V ≤ W) (p : Submonoid (chartRing W))
    (hM : NativeActualModuleLocalizes W V h M p)
    (hN : NativeActualModuleLocalizes W V h N p)
    (onto : Function.Surjective (fun x : chartSections W M => g.val.app (op W) x)) :
    Function.Surjective (fun x : chartSections V M => g.val.app (op V) x) := by
  let R : CommRingCat.{u} := X.presheaf.obj (op W)
  let D : CommRingCat.{u} := X.presheaf.obj (op V)
  letI : Algebra R D := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  letI : Module R (chartSections V M) := nativeActualSectionModule W V h M
  letI : Module R (chartSections V N) := nativeActualSectionModule W V h N
  letI : IsScalarTower R D (chartSections V M) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R D (chartSections V N) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let qW : chartSections W M →ₗ[R] chartSections W N := (g.val.app (op W)).hom
  let qVD : chartSections V M →ₗ[D] chartSections V N := (g.val.app (op V)).hom
  let qV : chartSections V M →ₗ[R] chartSections V N := qVD.restrictScalars R
  let rM : chartSections W M →ₗ[R] chartSections V M := nativeActualSectionsRestriction W V h M
  let rN : chartSections W N →ₗ[R] chartSections V N := nativeActualSectionsRestriction W V h N
  letI : IsLocalizedModule p rM := hM
  letI : IsLocalizedModule p rN := hN
  have comm : qV.comp rM = rN.comp qW := by
    apply LinearMap.ext
    intro x
    change g.val.app (op V) (M.val.map (homOfLE h).op x) =
      N.val.map (homOfLE h).op (g.val.app (op W) x)
    exact PresheafOfModules.naturality_apply g.val (homOfLE h).op x
  change Function.Surjective qV
  exact actualLocalizedMap_surj_of_read p rM rN qW qV comm onto

#print axioms nativeActualModule_sectionSurj_of_localizingSections
end HigherReconstruction.D5ActualAffine
end
