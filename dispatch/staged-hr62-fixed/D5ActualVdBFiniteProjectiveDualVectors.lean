import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Basic

/-! For a finite projective module, a specified generating family of
its dual admits a dual identity with vectors of that same module.
Only a section-module split is chosen here. No natural frame on
every subopen is extracted from the algebraic split. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped BigOperators

universe u v
variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

theorem actualVdB_dualVectors_of_finiteProjective {r : ℕ} (p : Fin r → (M →ₗ[R] R))
    (gen : ∀ l : M →ₗ[R] R, ∃ a : Fin r → R, ∀ x : M, l x = ∑ i, a i * p i x) :
    ∃ b : Fin r → M, ∀ x : M, (∑ i, p i x • b i) = x := by
  obtain ⟨n, u, hu⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let q : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R u
  have hq : LinearMap.range q = ⊤ := (Fintype.range_linearCombination R u).trans hu
  obtain ⟨i, hi⟩ := q.exists_rightInverse_of_surjective hq
  let l (j : Fin n) : M →ₗ[R] R :=
    (LinearMap.proj j : (Fin n → R) →ₗ[R] R).comp i
  choose a ha using fun j : Fin n => gen (l j)
  let b (k : Fin r) : M := ∑ j : Fin n, a j k • u j
  refine ⟨b, fun x => ?_⟩
  calc
    (∑ k : Fin r, p k x • b k) = ∑ k : Fin r, ∑ j : Fin n, (a j k * p k x) • u j := by
      apply Finset.sum_congr rfl
      intro k _
      change p k x • (∑ j : Fin n, a j k • u j) = ∑ j : Fin n, (a j k * p k x) • u j
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul, mul_comm (p k x) (a j k)]
    _ = ∑ j : Fin n, ∑ k : Fin r, (a j k * p k x) • u j := Finset.sum_comm
    _ = ∑ j : Fin n, l j x • u j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ha j x, Finset.sum_smul]
    _ = q (i x) := rfl
    _ = x := DFunLike.congr_fun hi x

#print axioms actualVdB_dualVectors_of_finiteProjective
end HigherReconstruction.D5ActualAffine
end
