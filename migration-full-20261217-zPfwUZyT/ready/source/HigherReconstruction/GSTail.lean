import HigherReconstruction.GYOrder

/-!
# A noncommutative left residual and its product rule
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

variable (a : J) (x y : Free k J)

omit [Fintype J] in
theorem c_one (k : Type u) [Field k] (w : List J) :
    c k w (1 : Free k J) = if w=[] then 1 else 0 := unit_read w

theorem tail_one (k : Type u) [Field k] : tail a (1 : Free k J) = 0 := by
  apply free_ext
  intro w
  rw [tail_read,c_one,if_neg (by simp),map_zero]

theorem tail_add : tail a (x+y) = tail a x + tail a y := by
  apply free_ext
  intro w
  rw [tail_read,map_add,map_add,tail_read,tail_read]

theorem tail_smul (r : k) : tail a (r • x) = r • tail a x := by
  apply free_ext
  intro w
  rw [tail_read,map_smul,map_smul,tail_read]

theorem tail_mul : tail a (x*y) = augFree k J x • tail a y + tail a x * y := by
  apply free_ext
  intro w
  rw [tail_read,c_mul,sumCuts,map_add,map_smul,tail_read,c_mul]
  simp only [tail_read]
  rfl

theorem tail_letter (k : Type u) [Field k] (b : J) :
    tail a (letter k b) = if a=b then 1 else 0 := by
  apply free_ext
  intro w
  rw [tail_read,c_letter]
  by_cases h : a=b <;> simp [h,c_one]

theorem expand : x = augFree k J x • (1 : Free k J) + ∑ b, letter k b * tail b x := by
  apply free_ext
  intro w
  rw [map_add,map_smul,c_one,map_sum]
  cases w with
  | nil =>
    rw [if_pos rfl,smul_eq_mul,mul_one,Finset.sum_eq_zero,add_zero]
    · rfl
    · exact fun b _ => ((letter_order k b).mul_r (tail b x)) [] (by simp)
  | cons b w =>
    simp [letter_mul,tail_read]

#print axioms expand
#print axioms tail_mul
end Substitution
end HigherReconstruction.PCDual.GZ.Jacobi
