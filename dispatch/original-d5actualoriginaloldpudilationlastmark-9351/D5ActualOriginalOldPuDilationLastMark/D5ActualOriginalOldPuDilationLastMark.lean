import D5ActualOriginalOldPuNativeDilation
import D5ActualKMPrintedOldPuClearedReads

/-! The fourth printed reciprocal projective coordinate really
scales by s⁻¹ on full D(Pu). Cancel the same checked denominator
in the actual native sixth chart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

private theorem originalOldPuDilation_last_numerator (s : Kˣ) :
    originalOldPuBaseDilation K s (originalKMPrintedPuNumerator K (3 : Fin 4)) =
      MvPolynomial.C ((s⁻¹ : Kˣ) : K) * originalKMPrintedPuNumerator K (3 : Fin 4) := by
  have h : (3 : Fin 4).val = 3 := by decide
  simp only [originalKMPrintedPuNumerator, if_pos h, originalKMPrintedPu_lambda,
    map_mul, originalOldPuBaseDilation_V, originalOldPuBaseDilation_lambda, mul_assoc]

private theorem originalOldPuDilation_last_denominator (s : Kˣ) :
    originalOldPuBaseDilation K s (originalKMPrintedPuDenominator K (3 : Fin 4)) =
      originalKMPrintedPuDenominator K (3 : Fin 4) := by
  have h : (3 : Fin 4).val = 3 := by decide
  simp only [originalKMPrintedPuDenominator, if_pos h, originalKMPrintedPu_h,
    originalOldPuBaseDilation_H]

variable [CharZero K]

theorem originalOldPuNativeDilation_reads_printed_last (s : Kˣ) :
    originalOldPuNativeDilation K s (originalKMPrintedPuRatio K (3 : Fin 4)) =
      oldUBaseToPu K (MvPolynomial.C ((s⁻¹ : Kˣ) : K)) *
        originalKMPrintedPuRatio K (3 : Fin 4) := by
  let f := originalOldPuNativeDilation K s
  let q := originalKMPrintedPuRatio K (3 : Fin 4)
  let d := oldUBaseToPu K (originalKMPrintedPuDenominator K (3 : Fin 4))
  let n := oldUBaseToPu K (originalKMPrintedPuNumerator K (3 : Fin 4))
  let w := oldUBaseToPu K (MvPolynomial.C ((s⁻¹ : Kˣ) : K))
  have hd : f d = d := by
    change originalOldPuNativeDilation K s
      (oldUBaseToPu K (originalKMPrintedPuDenominator K (3 : Fin 4))) = _
    rw [originalOldPuNativeDilation_read, originalOldPuDilation_last_denominator]
  have hn : f n = w * n := by
    change originalOldPuNativeDilation K s
      (oldUBaseToPu K (originalKMPrintedPuNumerator K (3 : Fin 4))) = _
    rw [originalOldPuNativeDilation_read, originalOldPuDilation_last_numerator, map_mul]
  have hq : q * d = n := originalKMPrintedPu_ratio_mul_denominator K (3 : Fin 4)
  have hw : f q * d = (w * q) * d := by
    calc
      f q * d = f q * f d := congrArg (fun x => f q * x) hd.symm
      _ = f (q * d) := (f.map_mul _ _).symm
      _ = w * n := (congrArg f hq).trans hn
      _ = (w * q) * d := by rw [mul_assoc, hq]
  exact (originalKMPrintedPu_denominator_unit K (3 : Fin 4)).mul_right_cancel hw

#print axioms originalOldPuNativeDilation_reads_printed_last
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
