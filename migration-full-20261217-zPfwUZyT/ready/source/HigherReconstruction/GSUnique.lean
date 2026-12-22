import HigherReconstruction.GSTail
import HigherReconstruction.GYLift

/-!
# Agreement on letters implies equality for radical-separated targets
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace Substitution
variable {K : Type u} [Fintype J] [Fintype K]

variable {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

theorem agree {p q : Free k J →ₐ[k] A} (h : RadSep A)
    (hp : ∀ a, p (letter k a) ∈ Ring.jacobson A)
    (he : ∀ a, q (letter k a) = p (letter k a)) (x : Free k J) : q x = p x := by
  apply sub_eq_zero.mp
  apply h
  intro n
  induction n generalizing x with
  | zero =>
    rw [Submodule.pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    rw [expand x]
    simp only [map_add,map_smul,map_one,map_sum,map_mul,he,add_sub_add_left_eq_sub,
      ←Finset.sum_sub_distrib,←mul_sub]
    rw [Ideal.IsTwoSided.pow_succ]
    exact Submodule.sum_mem _ fun a _ => Ideal.mul_mem_mul (hp a) (ih _)

/-- A homomorphism from a free completion is automatically filtered if it sends
the distinguished letters to the augmentation ideal of the target. -/
theorem filtered {p : Free k J →ₐ[k] A} (hp : ∀ a, p (letter k a) ∈ Ring.jacobson A)
    {n : ℕ} {x : Free k J} (hx : Van n x) :
    p x ∈ (Ring.jacobson A)^n := by
  induction n generalizing x with
  | zero =>
    rw [Submodule.pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ n ih =>
    rw [decompose (hx.mono (show 1 ≤ n+1 by omega)),map_sum,Ideal.IsTwoSided.pow_succ]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_mul]
    exact Ideal.mul_mem_mul (hp a) (ih (tail_van hx a))

theorem ordered {p : Free k J →ₐ[k] Free k K} (hp : ∀ a, Van 1 (p (letter k a)))
    {n : ℕ} {x : Free k J} (hx : Van n x) : Van n (p x) :=
  (power_iff _ _).mp (filtered (p:=p) (fun a => (free_radical _).mpr (hp a)) hx)

#print axioms agree
#print axioms ordered
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
