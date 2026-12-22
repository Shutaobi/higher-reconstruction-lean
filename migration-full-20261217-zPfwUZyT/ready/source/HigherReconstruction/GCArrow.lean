import HigherReconstruction.GCBilinear
import HigherReconstruction.GCLimit

/-!
# Marked derivative on letters and prefixed completed words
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

namespace Chain
open Substitution
variable {K : Type u} [Fintype J] [Fintype K]

variable (i a : J) (x z : Free k J)

theorem D_zero : D i 0 z = 0 := DFunLike.congr_fun (map_zero (marked k i)) z

theorem D_zero₂ : D i x 0 = 0 := map_zero (marked k i x)

theorem D_one : D i 1 z = 0 := by
  rw [D_expand]
  simp only [tail_one,D_zero,zero_mul,Finset.sum_const_zero,zero_add]

theorem tail_prepend : tail i (letter k a * x) = if i=a then x else 0 := by
  apply free_ext
  intro w
  rw [tail_read,letter_mul]
  by_cases h : i=a <;> simp [h]

theorem D_prepend :
    D i (letter k a * x) z = (if i=a then x*z else 0) + D i x (z * letter k a) := by
  rw [D_expand,tail_prepend,Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [tail_prepend,if_pos rfl]
    split <;> simp
  · intro b _ h
    rw [tail_prepend,if_neg h,D_zero]

theorem D_letter : D i (letter k a) z = if i=a then z else 0 := by
  simpa only [mul_one,one_mul,D_one,add_zero] using D_prepend i a (1 : Free k J) z

#print axioms D_prepend
#print axioms D_letter
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
