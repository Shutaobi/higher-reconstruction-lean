import D5ActualSchemeAffineQCFullSubcategory
import D5ActualAtlasFiniteIntersectionRingLocalization
import Mathlib.RingTheory.Localization.BaseChange

/-! Isolate the actual principal-open base-change certificate supplied
by the affine QC condition, with its literal structure-ring restriction. -/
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

#print axioms nativeActualAffineQC_principal_isBaseChange
end HigherReconstruction.D5ActualAffine
end
