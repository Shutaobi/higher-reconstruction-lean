import HigherReconstruction.KYClock
import HigherReconstruction.KYReverse
import HigherReconstruction.KYGraded

/-!
# The extended substitution commutes with d on all completed series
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

open Weights
variable {W : Series k J} {V : Series k K}
  (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
  (F : Free k J ≃ₐ[k] Free k K)
  (h : CyEq (F (potential G.normal)) (potential H.normal))

include h in
theorem lift_d_letter (a : Tag J) :
    lift F (differential G (letter k a)) = differential H (lift F (letter k a)) := by
  rcases a with (b|b)|u
  · change lift F (differential G (ori k b)) = differential H (lift F (ori k b))
    rw [lift_ori,diff_closed H (base_degree H F _),ori,diff_closed G (letter_degree G (original b)),
      map_zero]
  · change lift F (differential G (rev k b)) = differential H (lift F (rev k b))
    rw [lift_rev,diff_revImage G H F h]
  · cases u
    change lift F (differential G (clock k J)) = differential H (lift F (clock k J))
    rw [diff_clock,lift_clock,diff_clock,lift_commutators]

include h in
theorem lift_d (x : Big k J) :
    lift F (differential G x) = differential H (lift F x) := by
  refine series_induction (P:=fun u => lift F (differential G u) = differential H (lift F u))
    ?_ ?_ ?_ ?_ ?_ x
  · change lift F (differential G 1) = differential H (lift F 1)
    rw [map_one (lift F),diff_closed G (one_degree G),diff_closed H (one_degree H),map_zero]
  · intro a b ha hb
    rw [map_add,map_add,map_add,map_add,ha,hb]
  · intro r u hu
    rw [map_smul,map_smul,map_smul,map_smul,hu]
  · intro a u hu
    rw [diff_mul G (letter_degree G _),map_add,map_mul,map_smul,map_mul,map_mul,
      diff_mul H (lift_degree_letter H F _),lift_d_letter G H F h,hu]
  · intro a ha
    apply sub_eq_zero.mp
    apply Van.zero_of_all
    intro n
    obtain ⟨s,hs⟩ := diff_cts G n
    obtain ⟨t,ht⟩ := diff_cts H n
    obtain ⟨u,hu,hgap⟩ := ha (max s t)
    have h₁ := order_map (lift F) (hs _ _ (hgap.mono (le_max_left s t)))
    rw [map_sub] at h₁
    have h₂ := order_map (lift F) (hgap.mono (le_max_right s t))
    rw [map_sub] at h₂
    have he := h₁.sub (ht _ _ h₂)
    rwa [hu,sub_sub_sub_cancel_right] at he

#print axioms lift_d_letter
#print axioms lift_d
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
