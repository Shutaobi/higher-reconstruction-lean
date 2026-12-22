import HigherReconstruction.KYSum

/-!
# Bilinearity of the base-changed derivative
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

variable (f : Free k J →ₐ[k] Free k K) (i : J) (x y : Free k J) (z t : Free k K)

theorem E_add₁ : E f i (x+y) z = E f i x z + E f i y z := by
  rw [E,map_add,D_add₁,map_add];rfl

theorem E_add₂ : E f i x (z+t) = E f i x z + E f i x t := by
  rw [E,map_add,D_add₂,map_add];rfl

theorem E_smul₁ (r : k) : E f i (r • x) z = r • E f i x z := by
  rw [E,map_smul,D_smul₁,map_smul];rfl

theorem E_smul₂ (r : k) : E f i x (r • z) = r • E f i x z := by
  rw [E,map_smul,D_smul₂,map_smul];rfl

theorem E_sub₁ : E f i (x-y) z = E f i x z - E f i y z := by
  rw [E,map_sub,D_sub₁,map_sub];rfl

theorem E_sub₂ : E f i x (z-t) = E f i x z - E f i x t := by
  rw [E,map_sub,D_sub₂,map_sub];rfl

theorem E_zero : E f i x 0 = 0 := by rw [E,map_zero,D_zero₂,map_zero]

theorem E_one : E f i 1 z = 0 := by rw [E,map_one,D_one,map_zero]

theorem E_sum {A : Type u} [Fintype A] (u : A → Free k K) :
    E f i x (∑ a, u a) = ∑ a, E f i x (u a) := by
  simp only [E,map_sum,D_sum₂]

theorem E_gap {n : ℕ} (h : Van (n+1) (x-y)) : Van n (E f i x z - E f i y z) := by
  rw [←E_sub₁]
  exact E_first _ _ _ _ h

#print axioms E_sum
#print axioms E_gap
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
