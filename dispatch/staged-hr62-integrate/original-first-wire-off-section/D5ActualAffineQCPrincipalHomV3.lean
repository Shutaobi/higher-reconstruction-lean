import D5ActualSchemeAffineQCFullSubcategory
import D5ActualAtlasFiniteIntersectionRingLocalization
import Mathlib.RingTheory.Localization.BaseChange

/-! Extend a linear map on the actual affine chart sections to any
actual principal subopen. Only the source sheaf needs the checked
affine-principal QC criterion; the target is an arbitrary O-module.
The extension reads the same two restriction maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j] (a : A)

local notation "U₀" => j.opensRange
local notation "W₀" => nativeActualChartBasicOpen j a
local notation "h₀" => nativeActualChartBasicOpen_le j a
local notation "R₀" => X.presheaf.obj (op U₀)
local notation "S₀" => X.presheaf.obj (op W₀)
local notation "RS₀" => nativeActualOpenRingRestriction U₀ W₀ h₀

private abbrev affineQCPrincipalPowers : Submonoid R₀ :=
  Submonoid.powers ((nativeActualChartRingIso j).inv a)

theorem nativeActualAffineQC_principal_isBaseChange
    (M : X.Modules) (qc : nativeActualAffineQC X M) :
    letI : Algebra R₀ S₀ := RingHom.toAlgebra RS₀
    letI : Module R₀ (chartSections W₀ M) := nativeActualSectionModule U₀ W₀ h₀ M
    letI : IsScalarTower R₀ S₀ (chartSections W₀ M) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    IsBaseChange (R := R₀) (M := chartSections U₀ M) (N := chartSections W₀ M) S₀
      (show chartSections U₀ M →ₗ[R₀] chartSections W₀ M from
        nativeActualSectionsRestriction U₀ W₀ h₀ M) := by
  letI : Algebra R₀ S₀ := RingHom.toAlgebra RS₀
  letI : Module R₀ (chartSections W₀ M) := nativeActualSectionModule U₀ W₀ h₀ M
  letI : IsScalarTower R₀ S₀ (chartSections W₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let r : chartSections U₀ M →ₗ[R₀] chartSections W₀ M := nativeActualSectionsRestriction U₀ W₀ h₀ M
  let D : Submonoid R₀ := affineQCPrincipalPowers j a
  letI : IsLocalization D S₀ :=
    nativeActualPrincipalOpenRing_localizes j W₀ a h₀ (nativeActualChartBasicOpen_preimage j a)
  letI : IsLocalizedModule D r := qc j a
  exact IsLocalizedModule.isBaseChange D S₀ r

variable (M N : X.Modules)

def nativeActualAffineQC_principalHom (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N) : chartSections W₀ M →ₗ[S₀] chartSections W₀ N := by
  letI : Algebra R₀ S₀ := RingHom.toAlgebra RS₀
  letI : Module R₀ (chartSections W₀ M) := nativeActualSectionModule U₀ W₀ h₀ M
  letI : Module R₀ (chartSections W₀ N) := nativeActualSectionModule U₀ W₀ h₀ N
  letI : IsScalarTower R₀ S₀ (chartSections W₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R₀ S₀ (chartSections W₀ N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let bc := nativeActualAffineQC_principal_isBaseChange j a M qc
  exact bc.lift ((nativeActualSectionsRestriction U₀ W₀ h₀ N).comp f)

theorem nativeActualAffineQC_principalHom_reads (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N)
    (x : chartSections U₀ M) :
    nativeActualAffineQC_principalHom j a M N qc f (nativeActualSectionsRestriction U₀ W₀ h₀ M x) =
      nativeActualSectionsRestriction U₀ W₀ h₀ N (f x) := by
  letI : Algebra R₀ S₀ := RingHom.toAlgebra RS₀
  letI : Module R₀ (chartSections W₀ M) := nativeActualSectionModule U₀ W₀ h₀ M
  letI : Module R₀ (chartSections W₀ N) := nativeActualSectionModule U₀ W₀ h₀ N
  letI : IsScalarTower R₀ S₀ (chartSections W₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R₀ S₀ (chartSections W₀ N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (nativeActualAffineQC_principal_isBaseChange j a M qc).lift_eq
    ((nativeActualSectionsRestriction U₀ W₀ h₀ N).comp f) x

theorem nativeActualAffineQC_principalHom_unique (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N)
    (g : chartSections W₀ M →ₗ[S₀] chartSections W₀ N)
    (read : ∀ x : chartSections U₀ M, g (nativeActualSectionsRestriction U₀ W₀ h₀ M x) =
      nativeActualSectionsRestriction U₀ W₀ h₀ N (f x)) :
    g = nativeActualAffineQC_principalHom j a M N qc f := by
  letI : Algebra R₀ S₀ := RingHom.toAlgebra RS₀
  letI : Module R₀ (chartSections W₀ M) := nativeActualSectionModule U₀ W₀ h₀ M
  letI : IsScalarTower R₀ S₀ (chartSections W₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (nativeActualAffineQC_principal_isBaseChange j a M qc).algHom_ext g _
    (fun x => (read x).trans (nativeActualAffineQC_principalHom_reads j a M N qc f x).symm)

#print axioms nativeActualAffineQC_principal_isBaseChange
#print axioms nativeActualAffineQC_principalHom_reads
#print axioms nativeActualAffineQC_principalHom_unique
end HigherReconstruction.D5ActualAffine
end
