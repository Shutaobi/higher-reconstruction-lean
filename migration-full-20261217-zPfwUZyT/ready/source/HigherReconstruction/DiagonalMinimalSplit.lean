import HigherReconstruction.DiagonalObservedL

/-!
# Minimality is automatic for any splitting of a nonlinear potential
-/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
variable {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalTensor Side
open DiagonalPoint DiagonalResidue
open FormalSeriesPartial

omit [Fintype I] in
theorem derivative_at_zero (x : P k I) (i : I) :
    constantCoeff (coordDeriv (R := k) i x) = coeff (bump i) x := by
  rw [← coeff_zero_eq_constantCoeff,coeff_partial]
  simp

include hb in
theorem constant_zero : constantCoeff F = 0 := by
  rw [← hb,map_sum]
  simp

include hb in
theorem first_coeff (i : I) : coeff (bump i) F = constantCoeff (b i) := by
  rw [← derivative_at_zero,← hb,map_sum,map_sum,Finset.sum_eq_single i]
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      constantCoeff_X,zero_mul,zero_add,derivative_at_zero,bump,coeff_index_single_self_X,mul_one]
  · intro j _ hj
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      constantCoeff_X,zero_mul,zero_add,derivative_at_zero,bump,coeff_index_single_X,
      if_neg (Ne.symm hj),mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

include hb in
theorem minimal_split (h : Nonlinear (embedPotential F)) (i : I) :
    constantCoeff (b i) = 0 := by
  have ht := h.linear i
  rw [embedPotential,coeff_map,first_coeff hb] at ht
  exact (algebraMap k (Periodic k)).injective (ht.trans (map_zero _).symm)

#print axioms constant_zero
#print axioms first_coeff
#print axioms minimal_split
end
end HigherReconstruction.DiagonalOrdinary
