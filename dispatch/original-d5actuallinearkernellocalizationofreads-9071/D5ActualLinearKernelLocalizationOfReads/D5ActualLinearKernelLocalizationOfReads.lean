import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! Exact kernel localization transported by two specified linear
reads. This does not supply localized input modules or identify a
sheaf with different kernel carriers. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

variable {R S M M' N N' K K' : Type*}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
variable [Module R M] [Module R M'] [Module R N] [Module R N']
variable [Module S M'] [Module S N'] [IsScalarTower R S M'] [IsScalarTower R S N']
variable [AddCommMonoid K] [AddCommMonoid K'] [Module R K] [Module R K']

theorem actualKernelLocalization_of_linearReads
    (p : Submonoid R) [IsLocalization p S]
    (f : M →ₗ[R] M') (f' : N →ₗ[R] N')
    [IsLocalizedModule p f] [IsLocalizedModule p f']
    (g : M →ₗ[R] N) (g' : M' →ₗ[R] N') (comm : g'.comp f = f'.comp g)
    (e : K ≃ₗ[R] LinearMap.ker g) (e' : K' ≃ₗ[R] LinearMap.ker g')
    (d : K →ₗ[R] K') (read : ∀ x : K, (e' (d x)).val = f (e x).val) :
    IsLocalizedModule p d := by
  have hmap : IsLocalizedModule.map p f f' g = g' :=
    IsLocalizedModule.linearMap_ext p f f' ((IsLocalizedModule.map_comp p f f' g).trans comm.symm)
  subst g'
  let k := LinearMap.toKerIsLocalized p f f' g
  letI : IsLocalizedModule p k := LinearMap.toKerLocalized_isLocalizedModule S p f f' g
  have eq : d = e'.symm.toLinearMap.comp (k.comp e.toLinearMap) := by
    apply LinearMap.ext
    intro x
    apply e'.injective
    change e' (d x) = e' (e'.symm (k (e x)))
    rw [LinearEquiv.apply_symm_apply]
    exact Subtype.ext (read x)
  rw [eq]
  letI : IsLocalizedModule p (k.comp e.toLinearMap) :=
    IsLocalizedModule.of_linearEquiv_right p k e
  exact IsLocalizedModule.of_linearEquiv p (k.comp e.toLinearMap) e'.symm

#print axioms actualKernelLocalization_of_linearReads
end HigherReconstruction.D5ActualAffine
end
