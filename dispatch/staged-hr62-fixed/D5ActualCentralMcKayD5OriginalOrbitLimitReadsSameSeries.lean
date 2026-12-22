import D5ActualCentralMcKayD5OriginalOrbitLimitQuotientLift
import D5ActualCentralMcKayD5AmbientOrbitFiniteCutoffCoeff

/-! For the specified rotation- and reflection-fixed upper series,
the exact original quotient class of its cutoff limit reads as that
same series. The proof uses one common finite cutoff per coefficient. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalD5McKayOrbitLimitQuotientLift_read_fixed (i z : K) (hi : i ^ 2 = -1)
    (hord : orderOf z = 6) (s : D5McKayUpperRing K)
    (hr : originalD5UpperRotation K z z⁻¹ s = s) (hs : originalD5UpperReflection K s = s) :
    originalD5DuValMcKayRead K i hi (originalD5McKayOrbitLimitQuotientLift K i s) = s := by
  apply MvPowerSeries.ext
  intro e
  let D : ℕ := max (originalD5McKayUpperCoeffCutoff K i e) (originalD5UpperTotalDegree e)
  have hkernel : originalD5McKayUpperCoeffCutoff K i e ≤ D := le_max_left _ _
  have hdegree : originalD5UpperTotalDegree e ≤ D := le_max_right _ _
  calc
    _ = MvPowerSeries.coeff (R := K) e
        (originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoff K i s D)) :=
      originalD5McKayOrbitLimitQuotientLift_coeff_eq_cutoff K i hi s e hkernel
    _ = _ := by
      rw [originalD5AmbientOrbitCutoff_image_coeff K i z hi hord s hr hs D e, if_pos hdegree]

#print axioms originalD5McKayOrbitLimitQuotientLift_read_fixed
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
