import HigherReconstruction.GSRecursive

/-!
# Linearity, unit and letter values for infinite substitutions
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

variable {f : J → Free k K} (hf : ∀ a, Van 1 (f a))

omit [Fintype K] in
theorem approx_add (n : ℕ) (x y : Free k J) :
    approx f n (x+y) = approx f n x + approx f n y := by
  induction n generalizing x y with
  | zero => rw [approx,approx,approx,add_zero]
  | succ n ih =>
    simp only [approx,map_add,add_smul,tail_add,ih,mul_add,Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

omit [Fintype K] in
theorem approx_smul (n : ℕ) (r : k) (x : Free k J) :
    approx f n (r • x) = r • approx f n x := by
  induction n generalizing x with
  | zero => rw [approx,approx,smul_zero]
  | succ n ih =>
    simp only [approx,map_smul,smul_eq_mul,mul_smul,tail_smul,ih,mul_smul_comm,smul_add,
      Finset.smul_sum]

def linearEval (f : J → Free k K) : Free k J →ₗ[k] Free k K where
  toFun := eval f
  map_add' := by
    intro x y
    apply free_ext
    intro w
    rw [map_add,eval,eval,eval,diag,diag,diag,fromList_eval,fromList_eval,fromList_eval,
        approx_add,map_add]
  map_smul' := by
    intro r x
    change eval f (r • x) = r • eval f x
    apply free_ext
    intro w
    rw [map_smul,eval,eval,diag,diag,fromList_eval,fromList_eval,approx_smul,map_smul]

theorem eval_add (x y : Free k J) : eval f (x+y) = eval f x + eval f y :=
  map_add (linearEval f) x y

theorem eval_smul (r : k) (x : Free k J) : eval f (r • x) = r • eval f x :=
  map_smul (linearEval f) r x

theorem eval_zero (f : J → Free k K) : eval f 0 = 0 := map_zero (linearEval f)

include hf in
theorem eval_one : eval f 1 = 1 := by
  rw [recurse hf]
  simp [tail_one,eval_zero]

include hf in
theorem eval_letter (b : J) : eval f (letter k b) = f b := by
  rw [recurse hf,Van.one.mp (letter_order k b),zero_smul,zero_add]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [tail_letter,if_pos rfl,eval_one hf,mul_one]
  · intro a _ ha
    rw [tail_letter,if_neg ha,eval_zero,mul_zero]

#print axioms eval_letter
#print axioms linearEval
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
