import D5ActualCentralMcKayD5OriginalNormalizedSliceReads

/-! Detect the zero original ambient series amongst the x-linear
representatives by applying the exact slice lemma to each coefficient. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalD5McKayUpperAmbient_normalized_eq_zero (i : K) (hi : i ^ 2 = -1)
    (f : Chart.Ring3 K) (hlin : originalD5AmbientXNormalized K f)
    (hF : originalD5McKayUpperAmbient K i f = 0) : f = 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [map_zero]
  exact originalD5McKayNormalizedSlice_coeff_zero_of_read_zero K i hi f hlin hF
    (Finsupp.weight originalD5AmbientOrbitWeight d) d rfl

#print axioms originalD5McKayUpperAmbient_normalized_eq_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
