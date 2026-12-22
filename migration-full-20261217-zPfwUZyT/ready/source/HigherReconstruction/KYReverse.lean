import HigherReconstruction.KYGradient
import HigherReconstruction.KYDiffE

/-!
# Compatibility of the reverse-arrow formula with the two potentials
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

theorem gradient_change {x : Free k J} {y : Free k K} (h : CyEq (F x) y) (a : J) :
    (∑ b : K, E (base F) a (F.symm (letter k b)) (incl k K (D b y 1))) =
    base F (D a x 1) := by
  have he := D_change F.symm a (F x) 1
  rw [AlgEquiv.symm_apply_apply,map_one] at he
  rw [he,Chain.rhs,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [←E_source (base F),←D_cyeq h b]
  congr 1
  rw [base_apply,AlgEquiv.apply_symm_apply]

theorem diff_revImage (h : CyEq (F (potential G.normal)) (potential H.normal)) (a : J) :
    differential H (revImage F a) = lift F (differential G (rev k a)) := by
  rw [diff_rev,lift_incl,←gradient_change F h,revImage,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [E_differential H F _ _ (rev_degree H _),diff_rev]

#print axioms gradient_change
#print axioms diff_revImage
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
