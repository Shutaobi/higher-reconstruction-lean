import D5ActualPrincipalCoverFiniteModule
import Mathlib.Algebra.Module.FinitePresentation

/-! For a single integral finite presentation candidate q, use the
actual localized q on each principal piece. Its localized kernel is
the localization of the same integral kernel, not a reselected
relation module. Lifting these local finite generators finishes q. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualFinitePresentation_of_principal_localizedCover_presentation
    {R F M I : Type*} [CommRing R] [Fintype I]
    [AddCommGroup F] [Module R F] [Module.FinitePresentation R F]
    [AddCommGroup M] [Module R M]
    (D F' N : I → Type*) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
    [∀ i, AddCommGroup (F' i)] [∀ i, Module R (F' i)] [∀ i, Module (D i) (F' i)]
    [∀ i, IsScalarTower R (D i) (F' i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module (D i) (N i)]
    [∀ i, IsScalarTower R (D i) (N i)]
    (a : I → R) (cover : Ideal.span (Set.range a) = ⊤)
    [∀ i, IsLocalization (Submonoid.powers (a i)) (D i)]
    (lF : ∀ i, F →ₗ[R] F' i) [∀ i, IsLocalizedModule (Submonoid.powers (a i)) (lF i)]
    (lM : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (Submonoid.powers (a i)) (lM i)]
    (q : F →ₗ[R] M) (hq : Function.Surjective q)
    (finiteF : ∀ i, Module.Finite (D i) (F' i))
    (fpM : ∀ i, Module.FinitePresentation (D i) (N i)) : Module.FinitePresentation R M := by
  let S (i : I) := Submonoid.powers (a i)
  let L (i : I) : Submodule (D i) (F' i) := (LinearMap.ker q).localized' (D i) (S i) (lF i)
  let u (i : I) : LinearMap.ker q →ₗ[R] L i :=
    (LinearMap.ker q).toLocalized' (D i) (S i) (lF i)
  letI : ∀ i, IsLocalizedModule (Submonoid.powers (a i)) (u i) := fun i => by
    change IsLocalizedModule (S i) ((LinearMap.ker q).toLocalized' (D i) (S i) (lF i))
    infer_instance
  have locFinite (i : I) : Module.Finite (D i) (L i) := by
    letI : Module.Finite (D i) (F' i) := finiteF i
    letI : Module.FinitePresentation (D i) (N i) := fpM i
    change Module.Finite (D i) ((LinearMap.ker q).localized' (D i) (S i) (lF i))
    rw [LinearMap.localized'_ker_eq_ker_localizedMap (D i) (S i) (lF i) (lM i) q]
    apply Module.Finite.iff_fg.mpr
    apply Module.FinitePresentation.fg_ker
    exact IsLocalizedModule.map_surjective (S i) (lF i) (lM i) q hq
  have kerFinite : Module.Finite R (LinearMap.ker q) :=
    actualModuleFinite_of_principal_localizedCover D (fun i => ↥(L i)) a cover u locFinite
  exact Module.finitePresentation_of_surjective q hq (Module.Finite.iff_fg.mp kerFinite)

#print axioms actualFinitePresentation_of_principal_localizedCover_presentation
end HigherReconstruction.D5ActualAffine
end
