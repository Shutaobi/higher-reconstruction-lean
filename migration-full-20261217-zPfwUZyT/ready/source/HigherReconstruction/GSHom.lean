import HigherReconstruction.GSLinear

/-!
# Substitution is a unital algebra homomorphism, not a pointwise formal rule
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

include hf in
theorem recurse_mul (x y : Free k J) :
    eval f (x*y) = augFree k J x • eval f y + ∑ a, f a * eval f (tail a x * y) := by
  rw [recurse hf (x*y),map_mul,mul_smul]
  simp only [tail_mul,eval_add,eval_smul]
  conv_rhs => lhs;rw [recurse hf y]
  simp only [mul_add,mul_smul_comm,Finset.sum_add_distrib,
    smul_add,Finset.smul_sum,add_assoc]

include hf in
theorem eval_mul (x y : Free k J) : eval f (x*y) = eval f x * eval f y := by
  apply sub_eq_zero.mp
  apply Van.zero_of_all
  intro n
  induction n generalizing x with
  | zero => exact Van.zero _
  | succ n ih =>
    rw [recurse_mul hf x y,recurse hf x,add_mul,smul_mul_assoc,one_mul,
      Finset.sum_mul,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    simp only [mul_assoc,←mul_sub]
    exact van_step hf fun _ => ih _

def hom : Free k J →ₐ[k] Free k K where
  toFun := eval f
  map_zero' := eval_zero _
  map_add' := eval_add
  map_one' := eval_one hf
  map_mul' := eval_mul hf
  commutes' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one,eval_smul,eval_one hf,Algebra.algebraMap_eq_smul_one]

theorem hom_letter (a : J) : hom hf (letter k a) = f a := eval_letter hf a

#print axioms hom
#print axioms hom_letter
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
