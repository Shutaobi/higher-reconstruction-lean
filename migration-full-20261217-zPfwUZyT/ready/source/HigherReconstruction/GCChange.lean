import HigherReconstruction.GCLeibniz

/-!
# Substitution of a potential with a marked insertion: change of coordinates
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

variable (F : Free k J ≃ₐ[k] Free k K) (i : K)

theorem change_order {n : ℕ} {x : Free k J} (hx : Van n x) : Van n (F x) := by
  rw [←power_iff,(freePres k J).equiv_iff F,power_iff]
  exact hx

def rhs (x z : Free k J) := ∑ a : J, D i (F (letter k a)) (F (D a x z))

theorem rhs_cons (b : J) (x z : Free k J) :
    rhs F i (letter k b*x) z =
    D i (F (letter k b)) (F x * F z) + rhs F i x (z * letter k b) := by
  simp only [rhs,D_prepend,map_add,D_add₂,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · rw [if_pos rfl,map_mul]
  · intro a _ ha
    rw [if_neg ha,map_zero,D_zero₂]

theorem rhs_order (x y z : Free k J) (n : ℕ) (h : Van (n+1) (x-y)) :
    Van n (rhs F i x z - rhs F i y z) := by
  rw [rhs,rhs,←Finset.sum_sub_distrib]
  apply van_sum
  intro a
  rw [←D_sub₂,←map_sub,←D_sub₁]
  exact D_second _ _ _ (change_order F (D_first _ _ _ h))

theorem D_change (x z : Free k J) : D i (F x) (F z) = rhs F i x z := by
  refine series_induction (P:=fun u => ∀ v, D i (F u) (F v) = rhs F i u v)
    ?_ ?_ ?_ ?_ ?_ x z
  · intro v
    simp only [rhs,map_one,D_one,map_zero,D_zero₂,Finset.sum_const_zero]
  · intro a b ha hb v
    rw [map_add,D_add₁,ha,hb]
    simp only [rhs,D_add₁,map_add,D_add₂,Finset.sum_add_distrib]
  · intro r u hu v
    rw [map_smul,D_smul₁,hu]
    simp only [rhs,D_smul₁,map_smul,D_smul₂,Finset.smul_sum]
  · intro a u hu v
    rw [map_mul,D_product,rhs_cons,←map_mul F v,hu]
  · intro a ha v
    refine extend_eq (f:=fun u => D i (F u) (F v)) (g:=fun u => rhs F i u v)
      ?_ (fun u t => rhs_order F i u t v) a ?_
    · intro u t n h
      rw [←D_sub₁,←map_sub]
      exact D_first _ _ _ (change_order F h)
    · intro n
      obtain ⟨u,hu,hv⟩ := ha n
      exact ⟨u,hu v,hv⟩

#print axioms D_change
end Chain
end HigherReconstruction.PCDual.GZ.Jacobi
