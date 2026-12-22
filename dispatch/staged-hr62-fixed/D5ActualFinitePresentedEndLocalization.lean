import Mathlib.Algebra.Module.FinitePresentation

/-! End over an actual localization of a finite-presented module.
The global section module need not be projective. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Module A N] [IsScalarTower R A N]
  (S : Submonoid R) [IsLocalization S A]
  (r : M →ₗ[R] N) [IsLocalizedModule S r]

theorem actualFinitePresentedModuleEndLocalization_reads
    (f : Module.End R M) (x : M) :
    IsLocalizedModule.mapExtendScalars S r r A f (r x) = r (f x) :=
  IsLocalizedModule.map_apply S r r f x

theorem actualFinitePresentedModuleEndLocalization
    [Module.FinitePresentation R M] :
    IsLocalizedModule S (IsLocalizedModule.mapExtendScalars S r r A) :=
  Module.FinitePresentation.isLocalizedModule_mapExtendScalars S r r A

theorem actualFiniteModuleEndLocalization_overNoetherian
    [IsNoetherianRing R] [Module.Finite R M] :
    IsLocalizedModule S (IsLocalizedModule.mapExtendScalars S r r A) := by
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact actualFinitePresentedModuleEndLocalization S r

#print axioms actualFinitePresentedModuleEndLocalization_reads
#print axioms actualFinitePresentedModuleEndLocalization
#print axioms actualFiniteModuleEndLocalization_overNoetherian
end HigherReconstruction.D5ActualAffine
end
