import D5ActualAffineQCPrincipalHomRead

/-! Uniqueness of the same principal-open lift, not requiring the target to be QC. -/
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

variable (M N : X.Modules)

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
  let rM : chartSections U₀ M →ₗ[R₀] chartSections W₀ M :=
    nativeActualSectionsRestriction U₀ W₀ h₀ M
  let bc : IsBaseChange (R := R₀) (M := chartSections U₀ M) (N := chartSections W₀ M) S₀ rM :=
    nativeActualAffineQC_principal_isBaseChange j a M qc
  let h : chartSections W₀ M →ₗ[S₀] chartSections W₀ N :=
    nativeActualAffineQC_principalHom j a M N qc f
  have hs (x : chartSections U₀ M) : g (rM x) = h (rM x) :=
    (read x).trans (nativeActualAffineQC_principalHom_reads j a M N qc f x).symm
  exact bc.algHom_ext g h hs

#print axioms nativeActualAffineQC_principalHom_unique
end HigherReconstruction.D5ActualAffine
end
