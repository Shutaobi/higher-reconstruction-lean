import D5ActualGlobalSectionBaseMap
import D5ActualContractionGammaHomNaturality
import D5ActualLocalizedModuleRestrictBase

/-! Restrict the literal section map over the actual top contraction
scalar, so the localization over R uses the original denominator,
rather than the whole independently constructed O(X) ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def nativeActualContractionSectionModule (π : X ⟶ Spec R) (W : X.Opens) (T : X.Modules) :
    Module R (chartSections W T) :=
  Module.compHom (chartSections W T)
    ((nativeActualOpenRingRestriction ⊤ W le_top).comp (nativeActualContractionGammaHom π))

def nativeActualContractionTopSectionRestrict (π : X ⟶ Spec R)
    (W : X.Opens) (T : X.Modules) :
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
    letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
    NativeActualGlobalSections T →ₗ[R] chartSections W T := by
  let B : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra R B := (nativeActualContractionGammaHom π).toAlgebra
  letI : Module B (chartSections W T) := nativeActualSectionModule ⊤ W le_top T
  letI : Module R (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
  letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
  letI : IsScalarTower R B (NativeActualGlobalSections T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R B (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : NativeActualGlobalSections T →ₗ[B] chartSections W T :=
    nativeActualSectionsRestriction ⊤ W le_top T
  exact f.restrictScalars R

theorem nativeActualContractionTopSectionRestrict_apply (π : X ⟶ Spec R)
    (W : X.Opens) (T : X.Modules) (x : NativeActualGlobalSections T) :
    nativeActualContractionTopSectionRestrict π W T x = nativeActualSectionsRestriction ⊤ W le_top T x := rfl

theorem nativeActualContractionTopSectionRestrict_localizes (π : X ⟶ Spec R)
    (W : X.Opens) (T : X.Modules) (a : R)
    (loc :
      letI : Module (X.presheaf.obj (op (⊤ : X.Opens))) (chartSections W T) :=
        nativeActualSectionModule ⊤ W le_top T
      IsLocalizedModule (Submonoid.powers (nativeActualContractionGammaHom π a))
        (show NativeActualGlobalSections T →ₗ[X.presheaf.obj (op (⊤ : X.Opens))] chartSections W T from
          nativeActualSectionsRestriction ⊤ W le_top T)) :
    letI : Module R (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
    letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
    IsLocalizedModule (Submonoid.powers a) (nativeActualContractionTopSectionRestrict π W T) := by
  let B : CommRingCat.{u} := X.presheaf.obj (op (⊤ : X.Opens))
  letI : Algebra R B := (nativeActualContractionGammaHom π).toAlgebra
  letI : Module B (chartSections W T) := nativeActualSectionModule ⊤ W le_top T
  letI : Module R (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule (nativeActualContractionGammaHom π) T
  letI : Module R (chartSections W T) := nativeActualContractionSectionModule π W T
  letI : IsScalarTower R B (NativeActualGlobalSections T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R B (chartSections W T) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : NativeActualGlobalSections T →ₗ[B] chartSections W T :=
    nativeActualSectionsRestriction ⊤ W le_top T
  have ll : IsLocalizedModule (Algebra.algebraMapSubmonoid B (Submonoid.powers a)) f := by
    change IsLocalizedModule ((Submonoid.powers a).map (algebraMap R B).toMonoidHom) f
    rw [Submonoid.map_powers]
    exact loc
  change IsLocalizedModule (Submonoid.powers a) (f.restrictScalars R)
  exact actualLocalizedModule_restrictBase (Submonoid.powers a) f ll

#print axioms nativeActualContractionSectionModule
#print axioms nativeActualContractionTopSectionRestrict_apply
#print axioms nativeActualContractionTopSectionRestrict_localizes
end HigherReconstruction.D5ActualAffine
end
