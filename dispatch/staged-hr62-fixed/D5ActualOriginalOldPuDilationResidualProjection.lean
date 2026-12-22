import D5ActualOriginalOldPuNativeDilation
import D5ActualKMPrintedOldPuClearedReads

/-! All four literal reciprocal residual projective coordinates
on the original full Pu chart, not just the last frame. Each
denominator is fixed and is a unit at that exact localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def originalOldPuPrintedPairWeight (s : Kˣ) (j : Fin 4) : K :=
  if j.val = 3 then ((s⁻¹ : Kˣ) : K) else ((s⁻¹ : Kˣ) : K)^(2-j.val)

theorem originalOldPuDilation_printed_denominator (s : Kˣ) (j : Fin 4) :
    originalOldPuBaseDilation K s (originalKMPrintedPuDenominator K j) =
      originalKMPrintedPuDenominator K j := by
  by_cases hj : j.val = 3
  · simp only [originalKMPrintedPuDenominator, if_pos hj, originalKMPrintedPu_h,
      originalOldPuBaseDilation_H]
  · simp only [originalKMPrintedPuDenominator, if_neg hj, originalKMPrintedPuTail, map_prod,
      originalKMPrintedPu_lambda, originalOldPuBaseDilation_lambda]

theorem originalOldPuDilation_printed_numerator (s : Kˣ) (j : Fin 4) :
    originalOldPuBaseDilation K s (originalKMPrintedPuNumerator K j) =
      MvPolynomial.C (originalOldPuPrintedPairWeight K s j) * originalKMPrintedPuNumerator K j := by
  by_cases hj : j.val = 3
  · simp only [originalKMPrintedPuNumerator, if_pos hj, originalOldPuPrintedPairWeight,
      originalKMPrintedPu_lambda, map_mul, originalOldPuBaseDilation_V,
      originalOldPuBaseDilation_lambda, mul_assoc]
  · simp only [originalKMPrintedPuNumerator, if_neg hj, originalOldPuPrintedPairWeight,
      originalKMPrintedPu_h, map_mul, map_pow, originalOldPuBaseDilation_V,
      originalOldPuBaseDilation_H, mul_pow, mul_assoc]

variable [CharZero K]

theorem originalOldPuNativeDilation_reads_printed_all (s : Kˣ) (j : Fin 4) :
    originalOldPuNativeDilation K s (originalKMPrintedPuRatio K j) =
      oldUBaseToPu K (MvPolynomial.C (originalOldPuPrintedPairWeight K s j)) *
        originalKMPrintedPuRatio K j := by
  let f := originalOldPuNativeDilation K s
  let q := originalKMPrintedPuRatio K j
  let d := oldUBaseToPu K (originalKMPrintedPuDenominator K j)
  let n := oldUBaseToPu K (originalKMPrintedPuNumerator K j)
  let w := oldUBaseToPu K (MvPolynomial.C (originalOldPuPrintedPairWeight K s j))
  have hd : f d = d := by
    change originalOldPuNativeDilation K s (oldUBaseToPu K (originalKMPrintedPuDenominator K j)) = _
    rw [originalOldPuNativeDilation_read, originalOldPuDilation_printed_denominator]
  have hn : f n = w * n := by
    change originalOldPuNativeDilation K s (oldUBaseToPu K (originalKMPrintedPuNumerator K j)) = _
    rw [originalOldPuNativeDilation_read, originalOldPuDilation_printed_numerator, map_mul]
  have hq : q * d = n := originalKMPrintedPu_ratio_mul_denominator K j
  have hw : f q * d = (w * q) * d := by
    calc
      f q * d = f q * f d := congrArg (fun b => f q * b) hd.symm
      _ = f (q * d) := (f.map_mul _ _).symm
      _ = w * n := (congrArg f hq).trans hn
      _ = _ := by rw [mul_assoc, hq]
  exact (originalKMPrintedPu_denominator_unit K j).mul_right_cancel hw

#print axioms originalOldPuDilation_printed_denominator
#print axioms originalOldPuDilation_printed_numerator
#print axioms originalOldPuNativeDilation_reads_printed_all
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
