import Mathlib.RingTheory.MvPowerSeries.Order

/-! Elementary homogeneous power-series operations, used below on
the actual lower and upper axes with their precise weights. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u v
variable (K : Type u) [Field K] {σ : Type v}

theorem originalD5MPS_monomial_weightedHomogeneous (w : σ → ℕ) (d : σ →₀ ℕ) (a : K) :
    MvPowerSeries.IsWeightedHomogeneous w (MvPowerSeries.monomial d a) (Finsupp.weight w d) := by
  intro e he
  exact congrArg (fun d : σ →₀ ℕ => Finsupp.weight w d)
    (MvPowerSeries.eq_of_coeff_monomial_ne_zero he)

theorem originalD5MPS_X_weightedHomogeneous (w : σ → ℕ) (j : σ) :
    MvPowerSeries.IsWeightedHomogeneous w (MvPowerSeries.X j : MvPowerSeries σ K) (w j) := by
  intro e he
  have hm : MvPowerSeries.coeff (R := K) e (MvPowerSeries.monomial (Finsupp.single j 1) (1 : K)) ≠ 0 := he
  rw [MvPowerSeries.eq_of_coeff_monomial_ne_zero hm, Finsupp.weight_single, one_smul]

theorem originalD5MPS_C_weightedHomogeneous (w : σ → ℕ) (a : K) :
    MvPowerSeries.IsWeightedHomogeneous w (MvPowerSeries.C a : MvPowerSeries σ K) 0 := by
  intro e he
  have hm : MvPowerSeries.coeff (R := K) e (MvPowerSeries.monomial (0 : σ →₀ ℕ) a) ≠ 0 := he
  rw [MvPowerSeries.eq_of_coeff_monomial_ne_zero hm, map_zero]

theorem originalD5MPS_pow_weightedHomogeneous (w : σ → ℕ) {f : MvPowerSeries σ K}
    {k : ℕ} (h : MvPowerSeries.IsWeightedHomogeneous w f k) (n : ℕ) :
    MvPowerSeries.IsWeightedHomogeneous w (f ^ n) (n * k) := by
  induction n with
  | zero =>
    intro e he
    rw [pow_zero] at he
    have hm : MvPowerSeries.coeff (R := K) e (MvPowerSeries.monomial (0 : σ →₀ ℕ) (1 : K)) ≠ 0 := he
    rw [MvPowerSeries.eq_of_coeff_monomial_ne_zero hm, map_zero, Nat.zero_mul]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

theorem originalD5MPS_neg_weightedHomogeneous (w : σ → ℕ) {f : MvPowerSeries σ K}
    {k : ℕ} (h : MvPowerSeries.IsWeightedHomogeneous w f k) :
    MvPowerSeries.IsWeightedHomogeneous w (-f) k := by
  intro e he
  apply h
  intro hz
  exact he (by rw [map_neg, hz, neg_zero])

#print axioms originalD5MPS_X_weightedHomogeneous
#print axioms originalD5MPS_C_weightedHomogeneous
#print axioms originalD5MPS_pow_weightedHomogeneous
#print axioms originalD5MPS_neg_weightedHomogeneous
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
