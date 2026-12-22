import D5ActualCentralMcKayD5UpperReflectionCoeff

/-! The signed reflection read on the two actual monomials
(ab)^n(a^6)^k and (ab)^n(b^6)^k. No rotation hypothesis or statement
about the full completed invariant ring is needed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (X monomial)
universe u

def originalD5UpperSixLeftExponent (n k : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false (n + 6 * k) + Finsupp.single true n

def originalD5UpperSixRightExponent (n k : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false n + Finsupp.single true (n + 6 * k)

theorem originalD5UpperSixExponent_swap (n k : ℕ) :
    originalD5UpperSwapIndex (originalD5UpperSixLeftExponent n k) =
      originalD5UpperSixRightExponent n k := by
  apply Finsupp.ext
  intro j
  cases j
  · rw [originalD5UpperSwapIndex_first]
    simp [originalD5UpperSixLeftExponent, originalD5UpperSixRightExponent]
  · rw [originalD5UpperSwapIndex_second]
    simp [originalD5UpperSixLeftExponent, originalD5UpperSixRightExponent]

variable (K : Type u) [Field K]

theorem originalD5UpperSixLeft_monomial (n k : ℕ) :
    monomial (originalD5UpperSixLeftExponent n k) (1 : K) =
      (((X false : D5McKayUpperRing K) * X true) ^ n) * ((X false) ^ 6) ^ k := by
  calc
    _ = (X false : D5McKayUpperRing K) ^ (n + 6 * k) * (X true) ^ n := by
      simp only [originalD5UpperSixLeftExponent, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
    _ = _ := by
      rw [pow_add, pow_mul, mul_pow]
      ac_rfl

theorem originalD5UpperSixRight_monomial (n k : ℕ) :
    monomial (originalD5UpperSixRightExponent n k) (1 : K) =
      (((X false : D5McKayUpperRing K) * X true) ^ n) * ((X true) ^ 6) ^ k := by
  calc
    _ = (X false : D5McKayUpperRing K) ^ n * (X true) ^ (n + 6 * k) := by
      simp only [originalD5UpperSixRightExponent, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul]
    _ = _ := by
      rw [pow_add, pow_mul, mul_pow]
      ac_rfl

theorem originalD5UpperReflection_fixed_sixPair (f : D5McKayUpperRing K)
    (hf : originalD5UpperReflection K f = f) (n k : ℕ) :
    MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n k) f =
      (-1 : K) ^ n * MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent n k) f := by
  have hread : originalD5UpperSixLeftExponent n k true = n := by
    simp [originalD5UpperSixLeftExponent]
  simpa only [hread, originalD5UpperSixExponent_swap] using
    (originalD5UpperReflection_fixed_iff K f).mp hf (originalD5UpperSixLeftExponent n k)

#print axioms originalD5UpperSixExponent_swap
#print axioms originalD5UpperSixLeft_monomial
#print axioms originalD5UpperSixRight_monomial
#print axioms originalD5UpperReflection_fixed_sixPair
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
