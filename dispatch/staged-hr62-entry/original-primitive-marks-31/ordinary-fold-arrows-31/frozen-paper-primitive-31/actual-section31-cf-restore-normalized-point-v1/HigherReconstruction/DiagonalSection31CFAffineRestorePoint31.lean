import HigherReconstruction.DiagonalSection31CFPrintedNormalizedAngle31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

universe z
variable {K : Type z} [Field K]

/-- The affine inverse chart coordinates retain the original anchor;
in particular no normalizer or ordinate is chosen separately. -/
def cf31RestorePoint (p₀ x : K × K) : K × K :=
  cf31AffinePoint p₀.1 p₀.2 x

theorem cf31Restore_normalizedPoint {p₀ : K × K} (h : p₀.2 ≠ 0) (v : K × K) :
    cf31RestorePoint p₀ (cf31NormalizePoint p₀ v) = v := by
  have u : p₀.2 * p₀.2⁻¹ = 1 := mul_inv_cancel₀ h
  apply Prod.ext
  · change p₀.2 * (p₀.2⁻¹ * v.1 + (-p₀.1 / p₀.2)) + p₀.1 = v.1
    rw [mul_add, ← mul_assoc, u, one_mul, div_eq_mul_inv]
    have c : p₀.2 * (-p₀.1 * p₀.2⁻¹) = -p₀.1 := by
      calc
        _ = (p₀.2 * p₀.2⁻¹) * (-p₀.1) := by ac_rfl
        _ = _ := by rw [u, one_mul]
    rw [c, ← add_assoc, neg_add_cancel, add_zero]
  · change p₀.2 * (p₀.2⁻¹ * v.2) = v.2
    rw [← mul_assoc, u, one_mul]

theorem cf31Normalize_restoredPoint {p₀ : K × K} (h : p₀.2 ≠ 0) (v : K × K) :
    cf31NormalizePoint p₀ (cf31RestorePoint p₀ v) = v := by
  have u : p₀.2⁻¹ * p₀.2 = 1 := inv_mul_cancel₀ h
  apply Prod.ext
  · change p₀.2⁻¹ * (p₀.2 * v.1 + p₀.1) + (-p₀.1 / p₀.2) = v.1
    rw [mul_add, ← mul_assoc, u, one_mul, div_eq_mul_inv, neg_mul,
      mul_comm p₀.2⁻¹ p₀.1, ← add_assoc, add_neg_cancel, add_zero]
  · change p₀.2⁻¹ * (p₀.2 * v.2) = v.2
    rw [← mul_assoc, u, one_mul]

theorem cf31Restore_point_i (p₀ : K × K) :
    cf31RestorePoint p₀ ((0 : K), (1 : K)) = p₀ := by
  apply Prod.ext
  · change p₀.2 * 0 + p₀.1 = p₀.1
    rw [mul_zero, zero_add]
  · change p₀.2 * 1 = p₀.2
    exact mul_one _

#print axioms cf31Restore_normalizedPoint
#print axioms cf31Normalize_restoredPoint
#print axioms cf31Restore_point_i
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
