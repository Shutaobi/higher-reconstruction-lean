import D5ActualCentralMcKayD5UpperKernelProductLeadingTail
import D5ActualCentralMcKayD5UpperOrbitDegree

/-! The actual upper coefficient kernel has no term below its original
b-leading exponent. At that exact native two-coordinate address the
ground coefficient is the stated nonzero scalar. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (X)
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K

theorem originalD5McKayUpperKernelLeadExponent_true (d : Chart.Axis →₀ ℕ) :
    originalD5McKayUpperKernelLeadExponent d true = 2 * d Chart.Axis.u + d Chart.Axis.x :=
  originalD5UpperSixLeftExponent_true _ _

private theorem originalD5McKayUpperKernelTail_coeff_zero (e : Bool →₀ ℕ) (v : U)
    (n : ℕ) (h : e true < n) :
    MvPowerSeries.coeff (R := K) e ((X true : U) ^ n * v) = 0 := by
  have hdiv : (X true : U) ^ n ∣ (X true : U) ^ n * v := ⟨v, rfl⟩
  exact (MvPowerSeries.X_pow_dvd_iff.mp hdiv) e h

theorem originalD5McKayUpperCoeffKernel_at_lead (i : K) (d : Chart.Axis →₀ ℕ) :
    originalD5McKayUpperCoeffKernel K i (originalD5McKayUpperKernelLeadExponent d) d =
      originalD5McKayUpperKernelScale K i d := by
  obtain ⟨v, hv⟩ := originalD5McKayUpperKernelProduct_leadingTail K i d
  have hz := originalD5McKayUpperKernelTail_coeff_zero K (originalD5McKayUpperKernelLeadExponent d)
    v (2 * d Chart.Axis.u + d Chart.Axis.x + 6)
      (by rw [originalD5McKayUpperKernelLeadExponent_true]; omega)
  rw [originalD5McKayUpperCoeffKernel_eq_product_coeff, hv, map_add,
    MvPowerSeries.coeff_monomial_same, hz, add_zero]

theorem originalD5McKayUpperCoeffKernel_zero_below_b_lead (i : K) (d : Chart.Axis →₀ ℕ)
    (e : Bool →₀ ℕ) (he : e true < 2 * d Chart.Axis.u + d Chart.Axis.x) :
    originalD5McKayUpperCoeffKernel K i e d = 0 := by
  obtain ⟨v, hv⟩ := originalD5McKayUpperKernelProduct_leadingTail K i d
  have hz := originalD5McKayUpperKernelTail_coeff_zero K e v
    (2 * d Chart.Axis.u + d Chart.Axis.x + 6) (by omega)
  have hne : e ≠ originalD5McKayUpperKernelLeadExponent d := by
    intro hh
    rw [hh, originalD5McKayUpperKernelLeadExponent_true] at he
    exact lt_irrefl _ he
  rw [originalD5McKayUpperCoeffKernel_eq_product_coeff, hv, map_add,
    MvPowerSeries.coeff_monomial_ne hne, hz, add_zero]

theorem originalD5McKayUpperKernelScale_ne_zero [CharZero K] (i : K) (hi : i ^ 2 = -1)
    (d : Chart.Axis →₀ ℕ) : originalD5McKayUpperKernelScale K i d ≠ 0 := by
  have hi0 : i ≠ 0 := by
    intro h
    have hh : (0 : K) = -1 := by simpa [h] using hi
    exact (neg_ne_zero.mpr one_ne_zero) hh.symm
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero two_ne_zero))
    (pow_ne_zero _ (div_ne_zero hi0 two_ne_zero))

#print axioms originalD5McKayUpperCoeffKernel_at_lead
#print axioms originalD5McKayUpperCoeffKernel_zero_below_b_lead
#print axioms originalD5McKayUpperKernelScale_ne_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
