import D5ActualAffineQCPrincipalHom

/-! Naturality of the actual chart-section extension on nested
principal opens of the very same affine chart. The two candidate
maps are compared over the intermediate section ring, and equality
is checked on the actual localized source. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}
variable (j : Spec A ⟶ X) [IsOpenImmersion j] (a b : A)

local notation "U₀" => j.opensRange
local notation "V₀" => nativeActualChartBasicOpen j a
local notation "W₀" => nativeActualChartBasicOpen j b
local notation "hᵥ" => nativeActualChartBasicOpen_le j a
local notation "h𝓌" => nativeActualChartBasicOpen_le j b
local notation "R₀" => X.presheaf.obj (op U₀)
local notation "B₀" => X.presheaf.obj (op V₀)
local notation "S₀" => X.presheaf.obj (op W₀)

theorem nativeActualAffineQC_principalHom_natural
    (M N : X.Modules) (qc : nativeActualAffineQC X M)
    (f : chartSections U₀ M →ₗ[R₀] chartSections U₀ N)
    (h : W₀ ≤ V₀) (x : chartSections V₀ M) :
    nativeActualSectionsRestriction V₀ W₀ h N (nativeActualAffineQC_principalHom j a M N qc f x) =
      nativeActualAffineQC_principalHom j b M N qc f (nativeActualSectionsRestriction V₀ W₀ h M x) := by
  letI : Algebra R₀ B₀ := RingHom.toAlgebra (nativeActualOpenRingRestriction U₀ V₀ hᵥ)
  letI : Algebra B₀ S₀ := RingHom.toAlgebra (nativeActualOpenRingRestriction V₀ W₀ h)
  letI : Module R₀ (chartSections V₀ M) := nativeActualSectionModule U₀ V₀ hᵥ M
  letI : Module B₀ (chartSections W₀ M) := nativeActualSectionModule V₀ W₀ h M
  letI : Module B₀ (chartSections W₀ N) := nativeActualSectionModule V₀ W₀ h N
  letI : IsScalarTower R₀ B₀ (chartSections V₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B₀ S₀ (chartSections W₀ M) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B₀ S₀ (chartSections W₀ N) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let L : chartSections V₀ M →ₗ[B₀] chartSections W₀ N :=
    (nativeActualSectionsRestriction V₀ W₀ h N).comp (nativeActualAffineQC_principalHom j a M N qc f)
  let H : chartSections V₀ M →ₗ[B₀] chartSections W₀ N :=
    ((nativeActualAffineQC_principalHom j b M N qc f).restrictScalars B₀).comp
      (nativeActualSectionsRestriction V₀ W₀ h M)
  have e : L = H := by
    apply (nativeActualAffineQC_principal_isBaseChange j a M qc).algHom_ext
    intro y
    change nativeActualSectionsRestriction V₀ W₀ h N
        (nativeActualAffineQC_principalHom j a M N qc f (nativeActualSectionsRestriction U₀ V₀ hᵥ M y)) =
      nativeActualAffineQC_principalHom j b M N qc f
        (nativeActualSectionsRestriction V₀ W₀ h M (nativeActualSectionsRestriction U₀ V₀ hᵥ M y))
    calc
      _ = nativeActualSectionsRestriction V₀ W₀ h N (nativeActualSectionsRestriction U₀ V₀ hᵥ N (f y)) :=
        congrArg (fun z : chartSections V₀ N => nativeActualSectionsRestriction V₀ W₀ h N z)
          (nativeActualAffineQC_principalHom_reads j a M N qc f y)
      _ = nativeActualSectionsRestriction U₀ W₀ h𝓌 N (f y) :=
        (nativeActualSectionsRestriction_comp_apply U₀ V₀ W₀ hᵥ h N (f y)).symm
      _ = nativeActualAffineQC_principalHom j b M N qc f (nativeActualSectionsRestriction U₀ W₀ h𝓌 M y) :=
        (nativeActualAffineQC_principalHom_reads j b M N qc f y).symm
      _ = _ :=
        congrArg (fun z : chartSections W₀ M => nativeActualAffineQC_principalHom j b M N qc f z)
          (nativeActualSectionsRestriction_comp_apply U₀ V₀ W₀ hᵥ h M y)
  change L x = H x
  exact LinearMap.congr_fun e x

#print axioms nativeActualAffineQC_principalHom_natural
end HigherReconstruction.D5ActualAffine
end
