import HigherReconstruction.KYGrade

/-!
# The marked derivative preserves insertion degree for the original-arrow base map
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

variable {V : Series k K} (H : Gamma (bouquet K) V)
  (F : Free k J ≃ₐ[k] Free k K)

omit [Fintype J] in
theorem base_degree (x : Free k J) : base F x ∈ degree H 0 := incl_degree H _

theorem E_degree (i : J) (x : Free k J) {n : ℤ} {z : Big k K}
    (hz : z ∈ degree H n) : E (base F) i x z ∈ degree H n := by
  refine series_induction (P:=fun u =>
    ∀ v ∈ degree H n, E (base F) i u v ∈ degree H n) ?_ ?_ ?_ ?_ ?_ x z hz
  · intro v _
    rw [E_one]
    exact Submodule.zero_mem _
  · intro a b ha hb v hv
    rw [E_add₁]
    exact Submodule.add_mem _ (ha _ hv) (hb _ hv)
  · intro r u hu v hv
    rw [E_smul₁]
    exact Submodule.smul_mem _ _ (hu _ hv)
  · intro a u hu v hv
    rw [E_prepend]
    apply Submodule.add_mem
    · split
      · simpa only [zero_add] using mul_degree H (base_degree H F u) hv
      · exact Submodule.zero_mem _
    · apply hu
      simpa only [add_zero] using mul_degree H hv (base_degree H F (letter k a))
  · intro a ha v hv
    apply degree_limit
    intro m
    obtain ⟨u,hu,hgap⟩ := ha (m+1)
    exact ⟨_,hu v hv,E_gap _ _ _ _ _ hgap⟩

theorem lift_degree_letter (t : Tag J) : lift F (letter k t) ∈ degree H (-((graph J).deg t:ℤ)) := by
  rcases t with (a|a)|u
  · change lift F (ori k a) ∈ degree H 0
    rw [lift_ori]
    exact base_degree _ _ _
  · change lift F (rev k a) ∈ degree H (-1)
    rw [lift_rev,revImage]
    exact Submodule.sum_mem _ fun b _ => E_degree H F _ _ (rev_degree H b)
  · cases u
    change lift F (clock k J) ∈ degree H (-2)
    rw [lift_clock]
    exact letter_degree H (time PUnit.unit)

theorem lift_degree_mono (w : List (Tag J)) :
    lift F (mono k w) ∈ degree H (-(wtG w:ℤ)) := by
  induction w with
  | nil =>
    change lift F 1 ∈ degree H 0
    rw [map_one]
    exact one_degree H
  | cons a w ih =>
    rw [mono_cons,map_mul,wt_cons,Nat.cast_add,neg_add]
    exact mul_degree H (lift_degree_letter H F a) ih

#print axioms E_degree
#print axioms lift_degree_mono
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
