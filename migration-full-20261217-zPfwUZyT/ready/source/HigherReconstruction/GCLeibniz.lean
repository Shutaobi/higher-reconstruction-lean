import HigherReconstruction.GCInduction
import HigherReconstruction.GCArrow

/-!
# Marked cyclic Leibniz rule for completed noncommutative products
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

variable (i : J) (x y z : Free k J)

theorem D_product : D i (x*y) z = D i x (y*z) + D i y (z*x) := by
  refine series_induction (P:=fun u => ∀ v, D i (u*y) v = D i u (y*v) + D i y (v*u))
    ?_ ?_ ?_ ?_ ?_ x z
  · intro v
    rw [one_mul,D_one,mul_one,zero_add]
  · intro a b ha hb v
    rw [add_mul,D_add₁,D_add₁,mul_add,D_add₂,ha,hb]
    exact add_add_add_comm _ _ _ _
  · intro r u hu v
    rw [smul_mul_assoc,D_smul₁,D_smul₁,mul_smul_comm,D_smul₂,hu,smul_add]
  · intro a u hu v
    rw [mul_assoc,D_prepend,D_prepend,hu]
    simp only [mul_assoc,add_assoc]
  · intro a ha v
    refine extend_eq (f:=fun u => D i (u*y) v)
      (g:=fun u => D i u (y*v) + D i y (v*u)) ?_ ?_ a ?_
    · intro u t n h
      rw [←D_sub₁,←sub_mul]
      exact D_first _ _ _ (h.mul_r _)
    · intro u t n h
      rw [add_sub_add_comm,←D_sub₁,←D_sub₂,←mul_sub]
      exact (D_first _ _ _ h).add (D_second _ _ _ ((h.mono (by omega)).mul_l v))
    · intro n
      obtain ⟨u,hu,hv⟩ := ha n
      exact ⟨u,hu v,hv⟩

#print axioms D_product
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
