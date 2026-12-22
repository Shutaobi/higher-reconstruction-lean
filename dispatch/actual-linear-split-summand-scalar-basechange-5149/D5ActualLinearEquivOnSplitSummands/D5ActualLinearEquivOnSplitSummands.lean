import D5ActualRelativeSectionUnit

/-! Restriction of a literal linear equivalence to the same split
summands. The output is the specified smaller map, with inverse
formed from the actual inclusions and projections. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u
variable {S M M₀ N N₀ : Type u} [Semiring S]
variable [AddCommMonoid M] [Module S M] [AddCommMonoid M₀] [Module S M₀]
variable [AddCommMonoid N] [Module S N] [AddCommMonoid N₀] [Module S N₀]
variable (e : M ≃ₗ[S] N) (f : M₀ →ₗ[S] N₀)
variable (j : M₀ →ₗ[S] M) (p : M →ₗ[S] M₀) (j' : N₀ →ₗ[S] N) (p' : N →ₗ[S] N₀)
variable (s : ∀ x : M₀, p (j x) = x) (s' : ∀ y : N₀, p' (j' y) = y)
variable (readJ : ∀ x : M₀, j' (f x) = e (j x)) (readP : ∀ x : M, f (p x) = p' (e x))

def actualLinearEquivOnSplitSummands : M₀ ≃ₗ[S] N₀ := by
  let inv : N₀ → M₀ := fun x => p (e.symm (j' x))
  have h₁ : Function.LeftInverse inv f := by
    intro x
    change p (e.symm (j' (f x))) = x
    rw [readJ, LinearEquiv.symm_apply_apply, s]
  have h₂ : Function.RightInverse inv f := by
    intro y
    change f (p (e.symm (j' y))) = y
    rw [readP, LinearEquiv.apply_symm_apply, s']
  exact LinearEquiv.ofBijective f ⟨h₁.injective, h₂.surjective⟩

theorem actualLinearEquivOnSplitSummands_apply (x : M₀) :
    actualLinearEquivOnSplitSummands e f j p j' p' s s' readJ readP x = f x := rfl

#print axioms actualLinearEquivOnSplitSummands
#print axioms actualLinearEquivOnSplitSummands_apply
end HigherReconstruction.D5ActualAffine
end
