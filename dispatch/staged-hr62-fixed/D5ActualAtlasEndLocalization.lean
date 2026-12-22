import D5ActualAtlasEval
import D5ActualChartEndLocalization

/-! The End-localization adapter commutes with evaluating the same
endomorphism of the same sheaf on the two actual opens. The scalar
algebra is the scheme's restriction, and the tensor readback is explicitly
required to be the given sheaf's section restriction, not a new chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
universe u

variable {X : Scheme.{u}} (U W : X.Opens) (h : W ≤ U) (T : X.Modules)

def nativeOpenRestrictionAlgebra :
    Algebra (X.presheaf.obj (op U)) (X.presheaf.obj (op W)) :=
  (X.presheaf.map (homOfLE h).op).hom.toAlgebra

local notation "A₀" => X.presheaf.obj (op U)
local notation "A₁" => X.presheaf.obj (op W)
local notation "F₀" => chartSections U T
local notation "F₁" => chartSections W T

variable [Module.Finite A₀ F₀] [Module.Projective A₀ F₀]

theorem nativeChartEndLocalization_readsActual (s : A₀) :
    letI : Algebra A₀ A₁ := nativeOpenRestrictionAlgebra U W h
    letI : Module A₀ (Module.End A₁ F₁) :=
      Module.compHom (Module.End A₁ F₁) (algebraMap A₀ A₁)
    letI : IsScalarTower A₀ A₁ (Module.End A₁ F₁) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    ∀ [IsLocalization (Submonoid.powers s) A₁]
      (e : A₁ ⊗[A₀] F₀ ≃ₗ[A₁] F₁)
      (_ : ∀ x : F₀, e ((1:A₁) ⊗ₜ[A₀] x) = T.val.map (homOfLE h).op x),
      IsLocalizedModule (Submonoid.powers s) (nativeEndRestriction e) ∧
        ∀ f : T ⟶ T, nativeEndRestriction e (evalLinear U T f) = evalLinear W T f := by
  letI : Algebra A₀ A₁ := nativeOpenRestrictionAlgebra U W h
  letI : Module A₀ (Module.End A₁ F₁) :=
    Module.compHom (Module.End A₁ F₁) (algebraMap A₀ A₁)
  letI : IsScalarTower A₀ A₁ (Module.End A₁ F₁) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  intro hloc e readback
  refine ⟨nativeEndRestriction_localized (Submonoid.powers s) e,?_⟩
  intro f
  symm
  apply nativeEndRestriction_unique e
  intro x
  rw [readback,readback]
  exact evalLinear_restrict U W h T f x

#print axioms nativeChartEndLocalization_readsActual
end HigherReconstruction.D5ActualAffine
end
