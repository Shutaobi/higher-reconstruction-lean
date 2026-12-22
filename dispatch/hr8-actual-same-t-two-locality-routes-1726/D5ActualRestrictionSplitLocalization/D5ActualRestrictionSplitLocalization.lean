import Mathlib.Algebra.Module.LocalizedModule.Basic

/-! Localization descends across a genuinely commutative split rectangle.
The split arrows commute with the given maps; no replacement of either
source or target by an unrelated isomorphic module is made. -/
namespace HigherReconstruction.D5ActualAffine

theorem actualRestriction_isLocalizedModule_of_split
    {R M M' N N' : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    (S : Submonoid R) (f : M →ₗ[R] M') (t : N →ₗ[R] N')
    (i₀ : N →ₗ[R] M) (p₀ : M →ₗ[R] N)
    (i₁ : N' →ₗ[R] M') (p₁ : M' →ₗ[R] N')
    (loc : IsLocalizedModule S f)
    (split₀ : Function.LeftInverse p₀ i₀) (split₁ : Function.LeftInverse p₁ i₁)
    (readI : ∀ x, f (i₀ x) = i₁ (t x))
    (readP : ∀ x, p₁ (f x) = t (p₀ x)) :
    IsLocalizedModule S t := by
  constructor
  · intro s
    apply (Module.End.isUnit_iff _).mpr
    have unitOnM := (Module.End.isUnit_iff _).mp (loc.map_units s)
    constructor
    · intro x y e
      apply split₁.injective
      apply unitOnM.1
      change (s : R) • i₁ x = (s : R) • i₁ y
      change (s : R) • x = (s : R) • y at e
      simpa only [map_smul] using congrArg (fun z : N' => i₁ z) e
    · intro y
      obtain ⟨x, hx⟩ := unitOnM.2 (i₁ y)
      refine ⟨p₁ x, ?_⟩
      change (s : R) • x = i₁ y at hx
      change (s : R) • p₁ x = y
      rw [← p₁.map_smul, hx, split₁ y]
  · intro y
    obtain ⟨⟨x, s⟩, hx⟩ := loc.surj (i₁ y)
    refine ⟨(p₀ x, s), ?_⟩
    change (s : R) • i₁ y = f x at hx
    change (s : R) • y = t (p₀ x)
    calc
      _ = p₁ ((s : R) • i₁ y) := by rw [p₁.map_smul, split₁ y]
      _ = p₁ (f x) := congrArg (fun z : M' => p₁ z) hx
      _ = _ := readP x
  · intro x y e
    have ee : f (i₀ x) = f (i₀ y) :=
      (readI x).trans ((congrArg (fun z : N' => i₁ z) e).trans (readI y).symm)
    obtain ⟨s, hs⟩ := loc.exists_of_eq ee
    refine ⟨s, ?_⟩
    change (s : R) • i₀ x = (s : R) • i₀ y at hs
    change (s : R) • x = (s : R) • y
    simpa only [map_smul, split₀ x, split₀ y] using congrArg (fun z : M => p₀ z) hs

#print axioms actualRestriction_isLocalizedModule_of_split
end HigherReconstruction.D5ActualAffine
