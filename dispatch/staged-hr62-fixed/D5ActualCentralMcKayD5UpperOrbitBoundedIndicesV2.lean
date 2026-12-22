import D5ActualCentralMcKayD5UpperSixExponentNormalForm
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-! Finite cutoffs for the original upper orbits. Each non-diagonal
representative is listed once, indexed by its base exponent and positive gap of six. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

def originalD5UpperDiagonalThrough (D : ℕ) : Finset ℕ :=
  (Finset.range (D + 1)).filter (fun m => 4 * m ≤ D)

def originalD5UpperPairThrough (D : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (D + 1)).product (Finset.range (D + 1))).filter
    (fun p => 0 < p.2 ∧ 2 * p.1 + 6 * p.2 ≤ D)

theorem originalD5UpperDiagonalThrough_mem (D m : ℕ) :
    m ∈ originalD5UpperDiagonalThrough D ↔ 4 * m ≤ D := by
  simp only [originalD5UpperDiagonalThrough, Finset.mem_filter, Finset.mem_range]
  omega

theorem originalD5UpperPairThrough_mem (D : ℕ) (p : ℕ × ℕ) :
    p ∈ originalD5UpperPairThrough D ↔ 0 < p.2 ∧ 2 * p.1 + 6 * p.2 ≤ D := by
  simp only [originalD5UpperPairThrough, Finset.mem_filter,
    Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range]
  omega

theorem originalD5UpperPairThrough_even (D m k : ℕ) :
    (2 * m, k) ∈ originalD5UpperPairThrough D ↔
      0 < k ∧ 4 * m + 6 * k ≤ D := by
  rw [originalD5UpperPairThrough_mem]
  change (0 < k ∧ 2 * (2 * m) + 6 * k ≤ D) ↔ _
  omega

theorem originalD5UpperPairThrough_odd (D m k : ℕ) :
    (2 * m + 1, k) ∈ originalD5UpperPairThrough D ↔
      0 < k ∧ 4 * m + 6 * k + 2 ≤ D := by
  rw [originalD5UpperPairThrough_mem]
  change (0 < k ∧ 2 * (2 * m + 1) + 6 * k ≤ D) ↔ _
  omega

#print axioms originalD5UpperDiagonalThrough_mem
#print axioms originalD5UpperPairThrough_mem
#print axioms originalD5UpperPairThrough_even
#print axioms originalD5UpperPairThrough_odd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
