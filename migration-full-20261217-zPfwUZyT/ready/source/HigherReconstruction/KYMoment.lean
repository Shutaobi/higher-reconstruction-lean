import HigherReconstruction.KYInverse
import HigherReconstruction.KYTelescoping

/-!
# The extension preserves the entire degree −1 commutator moment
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

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

omit [Fintype J] [Fintype K] in
theorem map_bracket (f : Free k J →ₐ[k] Free k K) (x z : Free k J) :
    f (bracket x z) = bracket (f x) (f z) := by
  rw [bracket,bracket,map_sub,map_mul,map_mul]

omit [Fintype K] in
theorem bracket_sum (x : Free k K) (z : J → Free k K) :
    bracket x (∑ a, z a) = ∑ a, bracket x (z a) := by
  simp only [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]

def commutators (k J : Type u) [Field k] [Fintype J] : Big k J :=
  ∑ a : J, bracket (ori k a) (rev k a)

variable (F : Free k J ≃ₐ[k] Free k K)

theorem lift_commutators : lift F (commutators k J) = commutators k K := by
  simp only [commutators,map_sum,map_bracket,lift_ori,lift_rev,revImage,bracket_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [telescoping,base_apply,AlgEquiv.apply_symm_apply,incl_letter]

#print axioms lift_commutators
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
