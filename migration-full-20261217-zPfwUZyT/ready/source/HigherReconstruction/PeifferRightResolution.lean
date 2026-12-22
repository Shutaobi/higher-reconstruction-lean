import HigherReconstruction.PeifferExactCorner

/-! # Finite projective resolutions as a right global dimension input
Each step provides actual maps and short exactness. Length zero is a
projective module, not an assumption about generation after restriction.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable (T A : Type u) [CommRing T] [Ring A] [Algebra T A]

inductive Resolution : ∀ (X : Type u) [AddCommGroup X] [Module T X] [Module A X]
    [IsScalarTower T A X] [Module.Finite T X], ℕ → Prop where
  | base (X : Type u) [AddCommGroup X] [Module T X] [Module A X]
      [IsScalarTower T A X] [Module.Finite T X] [Module.Projective A X] :
      Resolution X 0
  | step {X P K : Type u} [AddCommGroup X] [Module T X] [Module A X]
      [IsScalarTower T A X] [Module.Finite T X]
      [AddCommGroup P] [Module T P] [Module A P] [IsScalarTower T A P]
      [Module.Finite T P] [Module.Projective A P]
      [AddCommGroup K] [Module T K] [Module A K] [IsScalarTower T A K] [Module.Finite T K]
      (i : K →ₗ[A] P) (p : P →ₗ[A] X) (inj : Function.Injective i)
      (onto : Function.Surjective p) (exactness : ∀ y, p y = 0 ↔ ∃ x, i x = y)
      {n : ℕ} (rest : Resolution K n) : Resolution X (n+1)

def ThreeBound : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module T X] [Module A X]
    [IsScalarTower T A X] [Module.Finite T X], ∃ n ≤ 3, Resolution T A X n

end HigherReconstruction.FiniteQuotient

