import HigherReconstruction.GSTail
import HigherReconstruction.GSConverge

/-!
# Recursive substitution with arbitrary source and target alphabets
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

variable (f : J → Free k K)

def approx : ℕ → Free k J → Free k K
  | 0, _ => 0
  | n+1, x => augFree k J x • (1 : Free k K) + ∑ a, f a * approx n (tail a x)

def eval (x : Free k J) : Free k K := diag (fun n => approx f n x)

variable {f} (hf : ∀ a, Van 1 (f a))

omit [Fintype K] in
include hf in
theorem stable (m n : ℕ) (h : n ≤ m) (x : Free k J) :
    Van n (approx f m x - approx f n x) := by
  induction n generalizing m x with
  | zero => exact Van.zero _
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [approx,approx,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
      simp only [←mul_sub]
      exact van_step hf fun _ => ih m (by omega) _

include hf in
theorem stable_eval (n : ℕ) (x : Free k J) :
    Van n (eval f x - approx f n x) :=
  diag_gap (fun m n h => stable hf m n h x) n

include hf in
theorem recurse (x : Free k J) :
    eval f x = augFree k J x • (1 : Free k K) + ∑ a, f a * eval f (tail a x) := by
  refine limit_unique (t:=fun n => approx f n x) (fun n => stable_eval hf n x) ?_
  intro n
  dsimp only
  cases n with
  | zero => exact Van.zero _
  | succ n =>
    rw [approx,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    simp only [←mul_sub]
    exact van_step hf fun _ => stable_eval hf n _

#print axioms recurse
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
