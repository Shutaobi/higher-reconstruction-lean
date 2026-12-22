import HROriginalKMClosedVTorusFactor

/-! The three separated binomial factors of this actual closed V
fibre are prime. The proof identifies each factor with the same
v-torus, with v=pq a unit by the monomial relation itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

private theorem closedVBinomial_v_unit (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsUnit (closedVTorusFactorMk K (1-closedVp K ^ m * closedVq K ^ n) (closedVv K)) := by
  let b := 1 - closedVp K ^ m * closedVq K ^ n
  let t := closedVTorusFactorMk K b
  have hh : t b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton b))
  change t (1 - closedVp K ^ m * closedVq K ^ n) = 0 at hh
  rw [map_sub, map_one] at hh
  have he : t (closedVp K ^ m * closedVq K ^ n) = 1 := (sub_eq_zero.mp hh).symm
  change IsUnit (t (closedVp K * closedVq K))
  apply isUnit_iff_exists_inv.mpr
  refine ⟨t (closedVp K ^ (m-1) * closedVq K ^ (n-1)), ?_⟩
  rw [← map_mul, ← he]
  congr 1
  calc
    _ = (closedVp K ^ (m-1) * closedVp K) * (closedVq K ^ (n-1) * closedVq K) := by ring
    _ = _ := by rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]

theorem closedVBinomial_zero_prime :
    (Ideal.span {1-closedVp K ^ 2 * closedVq K ^ 3}).IsPrime := by
  refine closedVFactor_prime K 0 (1-closedVp K ^ 2 * closedVq K ^ 3) (closedVp K) rfl
    (closedVBinomial_v_unit K 2 3 (by decide) (by decide)) ?_
  exact ⟨closedVp K * closedVq K ^ 2, by unfold closedVv; ring⟩

theorem closedVBinomial_one_prime :
    (Ideal.span {1-closedVp K * closedVq K ^ 2}).IsPrime := by
  refine closedVFactor_prime K 1 (1-closedVp K * closedVq K ^ 2)
    (closedVp K ^ 2 * closedVq K) rfl ?_ ?_
  · have h : 1-closedVp K ^ 1 * closedVq K ^ 2 = 1-closedVp K * closedVq K ^ 2 := by rw [pow_one]
    exact (congrArg (fun z : ClosedVPivotPoly K => IsUnit (closedVTorusFactorMk K z (closedVv K))) h).mp
      (closedVBinomial_v_unit K 1 2 (by decide) (by decide))
  · exact ⟨closedVq K, by unfold closedVv; ring⟩

theorem closedVBinomial_four_prime :
    (Ideal.span {1-closedVp K ^ 2 * closedVq K}).IsPrime := by
  refine closedVFactor_prime K 4 (1-closedVp K ^ 2 * closedVq K) (closedVq K) rfl ?_ ?_
  · have h : 1-closedVp K ^ 2 * closedVq K ^ 1 = 1-closedVp K ^ 2 * closedVq K := by rw [pow_one]
    exact (congrArg (fun z : ClosedVPivotPoly K => IsUnit (closedVTorusFactorMk K z (closedVv K))) h).mp
      (closedVBinomial_v_unit K 2 1 (by decide) (by decide))
  · exact ⟨closedVp K ^ 2 * closedVq K, by unfold closedVv; ring⟩

#print axioms closedVBinomial_zero_prime
#print axioms closedVBinomial_one_prime
#print axioms closedVBinomial_four_prime
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
