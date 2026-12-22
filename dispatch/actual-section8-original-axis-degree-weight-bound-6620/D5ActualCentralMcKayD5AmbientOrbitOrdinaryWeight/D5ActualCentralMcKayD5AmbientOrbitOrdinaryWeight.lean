import D5ActualCentralMcKayD5AmbientInvariantOrbitWeights
import Mathlib.Data.Finsupp.Weight

/-! On the literal lower Axis, the original ambient weight is bounded
by eight times the native ordinary degree of every exponent. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators

theorem originalD5AmbientOrbitWeight_le_eight (j : Chart.Axis) :
    originalD5AmbientOrbitWeight j ≤ 8 := by
  cases j <;> decide

theorem originalD5AmbientOrbitWeight_le_eight_degree (e : Chart.Axis →₀ ℕ) :
    Finsupp.weight originalD5AmbientOrbitWeight e ≤ 8 * Finsupp.degree e := by
  rw [Finsupp.weight_apply, Finsupp.degree, Finset.mul_sum]
  change (∑ j ∈ e.support, e j • originalD5AmbientOrbitWeight j) ≤
    ∑ j ∈ e.support, 8 * e j
  apply Finset.sum_le_sum
  intro j _
  rw [smul_eq_mul, Nat.mul_comm 8 (e j)]
  exact Nat.mul_le_mul_left (e j) (originalD5AmbientOrbitWeight_le_eight j)

#print axioms originalD5AmbientOrbitWeight_le_eight
#print axioms originalD5AmbientOrbitWeight_le_eight_degree
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
