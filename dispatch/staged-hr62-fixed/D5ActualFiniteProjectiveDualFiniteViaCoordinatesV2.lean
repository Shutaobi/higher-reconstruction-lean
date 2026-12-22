import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The dual of a finite projective section module is finite.
Use coordinates of one genuine finite free split, so the proof
does not import the unrelated infinite-dimensional dual theory. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open scoped BigOperators
universe u v

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]

theorem actualFiniteProjectiveDualFiniteViaCoordinates : Module.Finite R (M →ₗ[R] R) := by
  classical
  obtain ⟨n,q,i,_,_,split⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let v (j : Fin n) : M →ₗ[R] R := (LinearMap.proj j : (Fin n → R) →ₗ[R] R).comp i
  let f := Fintype.linearCombination R v
  refine Module.Finite.of_surjective f ?_
  intro l
  let g : (Fin n → R) →ₗ[R] R := l.comp q
  let b (j : Fin n) : Fin n → R := Pi.single j 1
  let a (j : Fin n) := g (b j)
  refine ⟨a, LinearMap.ext fun x => ?_⟩
  have coords : (∑ j : Fin n, (i x j) • b j) = i x := by
    funext k
    simp [b, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
  calc
    f a x = ∑ j : Fin n, a j * i x j := by
      change Fintype.linearCombination R v a x = _
      rw [Fintype.linearCombination_apply, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      calc
        (a j • v j) x = a j • (v j x) := LinearMap.smul_apply _ _ _
        _ = a j * i x j := smul_eq_mul _ _
    _ = ∑ j : Fin n, (i x j) • g (b j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = g (∑ j : Fin n, (i x j) • b j) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (g.map_smul (i x j) (b j)).symm
    _ = g (i x) := congrArg g coords
    _ = l x := congrArg l (DFunLike.congr_fun split x)

#print axioms actualFiniteProjectiveDualFiniteViaCoordinates
end HigherReconstruction.D5ActualAffine
end
