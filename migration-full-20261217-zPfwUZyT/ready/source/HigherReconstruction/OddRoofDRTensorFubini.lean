import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.BigOperators

/-! Finite tensor-sum regrouping. No geometric or CutFactor input. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.OrderedSplit.Fubini

open Finset
open scoped BigOperators TensorProduct

variable {k U V A B C P Q : Type*}
  [CommSemiring k] [AddCommMonoid U] [Module k U] [AddCommMonoid V] [Module k V]
  [Fintype A] [Fintype B] [Fintype C] [Fintype P] [Fintype Q]

theorem regroup (s : C → k) (L : A → C → P → U) (R : B → C → Q → V) :
    (∑ a, ∑ b, ∑ c, ∑ p, ∑ q, s c • (L a c p ⊗ₜ[k] R b c q)) =
      ∑ c, s c • ((∑ a, ∑ p, L a c p) ⊗ₜ[k] (∑ b, ∑ q, R b c q)) := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ p, ∑ q, s c • (L a c p ⊗ₜ[k] R b c q) := by
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ p, ∑ q, s c • (L a c p ⊗ₜ[k] R b c q) := sum_comm
    _ = ∑ c, ∑ a, ∑ p, ∑ b, ∑ q, s c • (L a c p ⊗ₜ[k] R b c q) := by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro c _
      rw [TensorProduct.sum_tmul,Finset.smul_sum]
      apply sum_congr rfl
      intro a _
      rw [TensorProduct.sum_tmul,Finset.smul_sum]
      apply sum_congr rfl
      intro p _
      rw [TensorProduct.tmul_sum,Finset.smul_sum]
      apply sum_congr rfl
      intro b _
      rw [TensorProduct.tmul_sum,Finset.smul_sum]

#print axioms regroup
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.OrderedSplit.Fubini
end
