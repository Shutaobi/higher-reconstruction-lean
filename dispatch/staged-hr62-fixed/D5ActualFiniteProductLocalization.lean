import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Finite products of the very same module localization arrows.
Use fixed offline Mathlib base-change and tensor equivalences rather
than importing a new convenience module. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct

theorem actualFiniteRestrictions_isLocalizedModule
    {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    {M N : I → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (S : Submonoid R) (f : ∀ i, M i →ₗ[R] N i)
    (loc : ∀ i, IsLocalizedModule S (f i)) :
    IsLocalizedModule S (LinearMap.pi fun i => (f i).comp (LinearMap.proj i)) := by
  let L := Localization S
  letI (i : I) : IsLocalizedModule S (f i) := loc i
  letI (i : I) : Module L (N i) := IsLocalizedModule.module S (f i)
  letI (i : I) : IsScalarTower R L (N i) := IsLocalizedModule.isScalarTower_module S (f i)
  let comp (i : I) : IsBaseChange L (f i) :=
    (isLocalizedModule_iff_isBaseChange S L (f i)).mp (loc i)
  rw [isLocalizedModule_iff_isBaseChange S L]
  apply IsBaseChange.of_equiv ((TensorProduct.piRight R L L M).trans
    (LinearEquiv.piCongrRight fun i => (comp i).equiv))
  intro x
  ext i
  simp [IsBaseChange.equiv_tmul]

#print axioms actualFiniteRestrictions_isLocalizedModule
end HigherReconstruction.D5ActualAffine
end
