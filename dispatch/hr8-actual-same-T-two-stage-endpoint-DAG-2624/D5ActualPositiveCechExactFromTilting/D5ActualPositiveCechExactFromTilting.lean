import HigherReconstruction.D5GeoTilting

/-! The positive acyclicity needed before the two original pullbacks
is deduced from original tilting and the explicit Ext-to-Cech
comparison. Merely knowing d²=0, or assuming the desired exactness
as part of the comparison, would not suffice. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Generation
open CategoryTheory
universe u

theorem actualExact_from_cohomology_subsingleton
    {B X Y Z : Type*} [CommRing B] [AddCommGroup X] [Module B X]
    [AddCommGroup Y] [Module B Y] [AddCommGroup Z] [Module B Z]
    {f : X →ₗ[B] Y} {g : Y →ₗ[B] Z} (sq : g.comp f = 0)
    (zeroCoh : Subsingleton (Coh f g)) : Function.Exact f g := by
  intro y
  constructor
  · intro hy
    let x : LinearMap.ker g := ⟨y, hy⟩
    have zero : (Submodule.Quotient.mk x : Coh f g) = 0 := zeroCoh.elim _ _
    have inRel := (Submodule.Quotient.mk_eq_zero _).mp zero
    change y ∈ LinearMap.range f at inRel
    exact inRel
  · rintro ⟨x,rfl⟩
    exact DFunLike.congr_fun sq x

theorem actualAugmentedCech_of_original_tilted_positive
    {B Λ E : Type*} [CommRing B] [AddCommGroup Λ] [Module B Λ]
    [AddCommGroup E] [Module B E]
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
    {i : Λ →ₗ[B] E} {d₀ : E →ₗ[B] M 0} {d : ∀ n, M n →ₗ[B] M (n+1)}
    (inj : Function.Injective i) (zero : Function.Exact i d₀)
    (sq₀ : (d 0).comp d₀ = 0) (sq : ∀ n, (d (n+1)).comp (d n) = 0)
    {C : Type*} [Category C] {S : ℤ → C ⥤ C} {T : C}
    (origTilt : Tilts S T)
    (sameComplex : ∀ n : ℕ, (T ⟶ (S ((n : ℤ) + 1)).obj T) ≃ positive d₀ d n) :
    Augmented i d₀ d := by
  have h (n : ℕ) : Subsingleton (positive d₀ d n) :=
    (Equiv.subsingleton_congr (sameComplex n)).mp (origTilt.2 ((n : ℤ) + 1) (by omega))
  exact ⟨inj, zero, actualExact_from_cohomology_subsingleton sq₀ (h 0),
    fun n => actualExact_from_cohomology_subsingleton (sq n) (h (n+1))⟩

#print axioms actualExact_from_cohomology_subsingleton
#print axioms actualAugmentedCech_of_original_tilted_positive
end HigherReconstruction.D5ActualAffine
end
