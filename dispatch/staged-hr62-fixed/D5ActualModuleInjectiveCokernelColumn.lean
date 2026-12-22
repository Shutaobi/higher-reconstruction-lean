import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! The first three actual injective presentations on the same scheme,
chosen from enough injectives by taking literal cokernels each time.
Only these ordinary arrows and their zero compositions are constructed. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable {X : Scheme.{u}}

abbrev NativeActualModuleInjectiveCokernelColumn (E : X.Modules) :=
  Σ p₀ : InjectivePresentation E,
    Σ p₁ : InjectivePresentation (cokernel p₀.f), InjectivePresentation (cokernel p₁.f)

def nativeActualModuleChooseInjectiveCokernelColumn
    (E : X.Modules) [EnoughInjectives X.Modules] : NativeActualModuleInjectiveCokernelColumn E :=
  let p₀ := (EnoughInjectives.presentation E).some
  let p₁ := (EnoughInjectives.presentation (cokernel p₀.f)).some
  let p₂ := (EnoughInjectives.presentation (cokernel p₁.f)).some
  ⟨p₀, p₁, p₂⟩

namespace NativeActualModuleInjectiveCokernelColumn

variable {E : X.Modules} (P : NativeActualModuleInjectiveCokernelColumn E)

abbrev d₀ : P.1.J ⟶ P.2.1.J := cokernel.π P.1.f ≫ P.2.1.f
abbrev d₁ : P.2.1.J ⟶ P.2.2.J := cokernel.π P.2.1.f ≫ P.2.2.f

theorem comp_d₀_zero : P.1.f ≫ P.d₀ = 0 := by
  change P.1.f ≫ (cokernel.π P.1.f ≫ P.2.1.f) = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

theorem d₀_comp_d₁_zero : P.d₀ ≫ P.d₁ = 0 := by
  change (cokernel.π P.1.f ≫ P.2.1.f) ≫ (cokernel.π P.2.1.f ≫ P.2.2.f) = 0
  calc
    _ = cokernel.π P.1.f ≫ ((P.2.1.f ≫ cokernel.π P.2.1.f) ≫ P.2.2.f) := by
      simp only [Category.assoc]
    _ = 0 := by rw [cokernel.condition, zero_comp, comp_zero]

#print axioms nativeActualModuleChooseInjectiveCokernelColumn
#print axioms comp_d₀_zero
#print axioms d₀_comp_d₁_zero
end NativeActualModuleInjectiveCokernelColumn
end HigherReconstruction.D5ActualAffine
end
