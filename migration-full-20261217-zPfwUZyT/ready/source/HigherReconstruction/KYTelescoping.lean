import HigherReconstruction.KYNatural
import HigherReconstruction.KYLinear

/-!
# Telescoping identity for base-changed cyclic derivatives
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

def bracket (x z : Free k K) := x * z - z * x

omit [Fintype K] in
theorem bracket_add₁ (x y z : Free k K) :
    bracket (x+y) z = bracket x z + bracket y z := by
  rw [bracket,bracket,bracket,add_mul,mul_add,sub_add_sub_comm]

omit [Fintype K] in
theorem bracket_add₂ (x z t : Free k K) :
    bracket x (z+t) = bracket x z + bracket x t := by
  rw [bracket,bracket,bracket,mul_add,add_mul,sub_add_sub_comm]

omit [Fintype K] in
theorem bracket_gap₁ (x y z : Free k K) {n : ℕ} (h : Van n (x-y)) :
    Van n (bracket x z - bracket y z) := by
  rw [bracket,bracket,sub_sub_sub_comm,←sub_mul,←mul_sub]
  exact (h.mul_r z).sub (h.mul_l z)

omit [Fintype K] in
theorem bracket_gap₂ (x z t : Free k K) {n : ℕ} (h : Van n (z-t)) :
    Van n (bracket x z - bracket x t) := by
  rw [bracket,bracket,sub_sub_sub_comm,←mul_sub,←sub_mul]
  exact (h.mul_l x).sub (h.mul_r x)

variable (f : Free k J →ₐ[k] Free k K)

def telescope (x : Free k J) (z : Free k K) :=
  ∑ i : J, bracket (f (letter k i)) (E f i x z)

theorem telescope_cons (a : J) (x : Free k J) (z : Free k K) :
    telescope f (letter k a * x) z =
    bracket (f (letter k a)) (f x*z) + telescope f x (z*f (letter k a)) := by
  simp only [telescope,E_prepend,bracket_add₂,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [if_pos rfl]
  · intro i _ hi
    rw [if_neg hi,bracket,mul_zero,zero_mul,sub_zero]

theorem telescoping (x : Free k J) (z : Free k K) :
    (∑ i : J, bracket (f (letter k i)) (E f i x z)) = bracket (f x) z := by
  refine series_induction (P:=fun u => ∀ v, telescope f u v = bracket (f u) v)
    ?_ ?_ ?_ ?_ ?_ x z
  · intro v
    simp only [telescope,E_one,bracket,map_one,mul_zero,zero_mul,one_mul,mul_one,sub_self,
      Finset.sum_const_zero]
  · intro a b ha hb v
    rw [map_add,bracket_add₁,←ha,←hb]
    simp only [telescope,E_add₁,bracket_add₂,Finset.sum_add_distrib]
  · intro r u hu v
    rw [map_smul,bracket,smul_mul_assoc,mul_smul_comm,←smul_sub]
    change telescope f (r • u) v = r • bracket (f u) v
    rw [←hu]
    simp only [telescope,E_smul₁,bracket,mul_smul_comm,smul_mul_assoc,smul_sub,Finset.smul_sum]
  · intro a u hu v
    rw [telescope_cons,hu,map_mul,bracket,bracket,bracket]
    simp only [mul_assoc,sub_add_sub_cancel]
  · intro a ha v
    refine extend_eq (f:=fun u => telescope f u v) (g:=fun u => bracket (f u) v)
      ?_ ?_ a ?_
    · intro u t n h
      simp only [telescope,←Finset.sum_sub_distrib]
      exact van_sum (fun _ => bracket_gap₂ _ _ _ (E_gap _ _ _ _ _ h))
    · intro u t n h
      apply bracket_gap₁
      rw [←map_sub]
      exact order_map f (h.mono (Nat.le_succ n))
    · intro n
      obtain ⟨u,hu,hv⟩ := ha n
      exact ⟨u,hu v,hv⟩

#print axioms telescoping
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
