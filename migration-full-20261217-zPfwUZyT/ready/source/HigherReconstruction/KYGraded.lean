import HigherReconstruction.KYGradeE
import HigherReconstruction.KYInverse

/-!
# The extended algebra isomorphism preserves and reflects every degree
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

variable {W : Series k J} {V : Series k K}
  (G : Gamma (bouquet J) W) (H : Gamma (bouquet K) V)
  (F : Free k J ≃ₐ[k] Free k K)

theorem lift_degree {n : ℤ} {x : Big k J} (hx : x ∈ degree G n) :
    lift F x ∈ degree H n := by
  apply degree_limit
  intro m
  refine ⟨lift F (Chain.truncate m x),?_,?_⟩
  · rw [Chain.truncate,map_sum]
    apply Submodule.sum_mem
    intro w _
    by_cases he : -(wtG w:ℤ) = n
    · rw [map_smul,←he]
      exact Submodule.smul_mem _ _ (lift_degree_mono H F w)
    · rw [(degree_iff G _ _).mp hx _ he,zero_smul,map_zero]
      exact Submodule.zero_mem _
  · rw [←map_sub]
    exact order_map _ (truncate_close _ _)

theorem lift_graded (x : Big k J) (n : ℤ) :
    lift F x ∈ degree H n ↔ x ∈ degree G n := by
  refine ⟨?_,lift_degree G H F⟩
  intro hx
  have h := lift_degree H G F.symm hx
  rwa [lift_left F x] at h

#print axioms lift_graded
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
