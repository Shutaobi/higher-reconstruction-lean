import HigherReconstruction.KYDiff
import HigherReconstruction.KYGradeE

/-!
# The differential acts on just the inserted element of a mixed derivative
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

variable {V : Series k K} (H : Gamma (bouquet K) V) (F : Free k J ≃ₐ[k] Free k K)

theorem E_differential (i : J) (x : Free k J) {n : ℤ} {z : Big k K}
    (hz : z ∈ degree H n) :
    differential H (E (base F) i x z) = E (base F) i x (differential H z) := by
  refine series_induction (P:=fun u => ∀ v ∈ degree H n,
    differential H (E (base F) i u v) = E (base F) i u (differential H v))
    ?_ ?_ ?_ ?_ ?_ x z hz
  · intro v _
    rw [E_one,E_one,map_zero]
  · intro a b ha hb v hv
    rw [E_add₁,E_add₁,map_add,ha v hv,hb v hv]
  · intro r u hu v hv
    rw [E_smul₁,E_smul₁,map_smul,hu v hv]
  · intro a u hu v hv
    have h := mul_degree H hv (base_degree H F (letter k a))
    rw [add_zero] at h
    rw [E_prepend,E_prepend,map_add,hu _ h,diff_right H hv (base_degree H F _)]
    split
    · rw [diff_left H (base_degree H F _)]
    · rw [map_zero]
  · intro a ha v hv
    apply sub_eq_zero.mp
    apply Van.zero_of_all
    intro m
    obtain ⟨l,hl⟩ := diff_cts H m
    obtain ⟨u,hu,hgap⟩ := ha (max l m+1)
    have h₁ := hl _ _ (E_gap (base F) i a u v (hgap.mono (Nat.succ_le_succ (le_max_left _ _))))
    have h₂ := E_gap (n:=m) (base F) i a u (differential H v)
      (hgap.mono (Nat.succ_le_succ (le_max_right _ _)))
    have he := h₁.sub h₂
    rwa [hu v hv,sub_sub_sub_cancel_right] at he

#print axioms E_differential
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
