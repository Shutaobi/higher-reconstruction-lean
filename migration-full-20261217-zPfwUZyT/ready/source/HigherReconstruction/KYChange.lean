import HigherReconstruction.KYNatural
import HigherReconstruction.KYLinear

/-!
# Mixed derivative chain rule, arbitrary composable complete maps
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

variable (f : Free k K →ₐ[k] Free k L) (g : Free k J →ₐ[k] Free k K) (i : K)

def twisted (x : Free k J) (z : Free k L) :=
  ∑ a : J, E f i (g (letter k a)) (E (f.comp g) a x z)

theorem twisted_cons (b : J) (x : Free k J) (z : Free k L) :
    twisted f g i (letter k b*x) z =
    E f i (g (letter k b)) (f (g x) * z) + twisted f g i x (z * f (g (letter k b))) := by
  simp only [twisted,E_prepend,E_add₂,Finset.sum_add_distrib,AlgHom.comp_apply]
  congr 1
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · rw [if_pos rfl]
  · intro a _ ha
    rw [if_neg ha,E_zero]

theorem twisted_order (x y : Free k J) (z : Free k L) (n : ℕ) (h : Van (n+1) (x-y)) :
    Van n (twisted f g i x z - twisted f g i y z) := by
  rw [twisted,twisted,←Finset.sum_sub_distrib]
  apply van_sum
  intro a
  rw [←E_sub₂]
  exact E_second _ _ _ _ (E_gap _ _ _ _ _ h)

theorem E_change (x : Free k J) (z : Free k L) :
    E f i (g x) z = ∑ a : J, E f i (g (letter k a)) (E (f.comp g) a x z) := by
  refine series_induction (P:=fun u => ∀ v, E f i (g u) v = twisted f g i u v)
    ?_ ?_ ?_ ?_ ?_ x z
  · intro v
    simp only [twisted,map_one,E_one,E_zero,Finset.sum_const_zero]
  · intro a b ha hb v
    rw [map_add,E_add₁,ha,hb]
    simp only [twisted,E_add₁,E_add₂,Finset.sum_add_distrib]
  · intro r u hu v
    rw [map_smul,E_smul₁,hu]
    simp only [twisted,E_smul₁,E_smul₂,Finset.smul_sum]
  · intro a u hu v
    rw [map_mul,E_product,twisted_cons,hu]
  · intro a ha v
    refine extend_eq (f:=fun u => E f i (g u) v) (g:=fun u => twisted f g i u v)
      ?_ (fun u t => twisted_order f g i u t v) a ?_
    · intro u t n h
      apply E_gap
      rw [←map_sub]
      exact order_map g h
    · intro n
      obtain ⟨u,hu,hv⟩ := ha n
      exact ⟨u,hu v,hv⟩

#print axioms E_change
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
