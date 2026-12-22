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
  let qV : chartSections V M →ₗ[R] chartSections V N := (g.val.app (op V)).hom.restrictScalars R
  let rM : chartSections W M →ₗ[R] chartSections V M := nativeActualSectionsRestriction W V h M
  let rN : chartSections W N →ₗ[R] chartSections V N := nativeActualSectionsRestriction W V h N
  letI : IsLocalizedModule p rM := hM
  letI : IsLocalizedModule p rN := hN
  have comm : qV.comp rM = rN.comp qW :=
    LinearMap.ext (PresheafOfModules.naturality_apply g.val (homOfLE h).op)
  have eq : IsLocalizedModule.map p rM rN qW = qV :=
    IsLocalizedModule.linearMap_ext p rM rN ((IsLocalizedModule.map_comp p rM rN qW).trans comm.symm)
  have onto' : Function.Surjective (IsLocalizedModule.map p rM rN qW) :=
    IsLocalizedModule.map_surjective p rM rN qW onto
  change Function.Surjective qV
  rw [← eq]
  exact onto'

#print axioms nativeActualModule_sectionSurj_of_localizingSections
end HigherReconstruction.D5ActualAffine
end
