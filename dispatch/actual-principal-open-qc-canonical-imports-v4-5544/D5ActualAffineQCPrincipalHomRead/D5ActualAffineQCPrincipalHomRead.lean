import D5ActualAffineQCPrincipalIsBaseChange

/-! The lift and its read are constructed together on the original principal open. -/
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

private def nativeActualAffineQC_principalHomPackage (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N) :
    {g : chartSections W₀ M →ₗ[S₀] chartSections W₀ N //
      ∀ x : chartSections U₀ M,
        g (nativeActualSectionsRestriction U₀ W₀ h₀ M x) =
          nativeActualSectionsRestriction U₀ W₀ h₀ N (f x)} := by
  letI : Algebra R₀ S₀ := RingHom.toAlgebra RS₀
  letI : Module R₀ (chartSections W₀ M) := nativeActualSectionModule U₀ W₀ h₀ M
  letI : Module R₀ (chartSections W₀ N) := nativeActualSectionModule U₀ W₀ h₀ N
  letI : IsScalarTower R₀ S₀ (chartSections W₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower R₀ S₀ (chartSections W₀ N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let rM : chartSections U₀ M →ₗ[R₀] chartSections W₀ M :=
    nativeActualSectionsRestriction U₀ W₀ h₀ M
  let rN : chartSections U₀ N →ₗ[R₀] chartSections W₀ N :=
    nativeActualSectionsRestriction U₀ W₀ h₀ N
  let bc : IsBaseChange (R := R₀) (M := chartSections U₀ M) (N := chartSections W₀ M) S₀ rM :=
    nativeActualAffineQC_principal_isBaseChange j a M qc
  let k : chartSections U₀ M →ₗ[R₀] chartSections W₀ N := rN.comp f
  refine ⟨bc.lift k, ?_⟩
  intro x
  change (bc.lift k) (rM x) = k x
  exact bc.lift_eq k x

def nativeActualAffineQC_principalHom (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N) :
    chartSections W₀ M →ₗ[S₀] chartSections W₀ N :=
  (nativeActualAffineQC_principalHomPackage j a M N qc f).val

theorem nativeActualAffineQC_principalHom_reads (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N)
    (x : chartSections U₀ M) :
    nativeActualAffineQC_principalHom j a M N qc f (nativeActualSectionsRestriction U₀ W₀ h₀ M x) =
      nativeActualSectionsRestriction U₀ W₀ h₀ N (f x) :=
  (nativeActualAffineQC_principalHomPackage j a M N qc f).property x

#print axioms nativeActualAffineQC_principalHom_reads
end HigherReconstruction.D5ActualAffine
end
