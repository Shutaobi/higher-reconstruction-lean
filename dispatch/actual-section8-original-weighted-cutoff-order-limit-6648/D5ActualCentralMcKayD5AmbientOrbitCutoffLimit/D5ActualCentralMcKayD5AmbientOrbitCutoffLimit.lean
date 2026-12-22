import D5ActualCentralMcKayD5AmbientOrbitCutoffCoeffStable

/-! The actual ambient candidate limit reads each coefficient at its
least sufficient cutoff, without assuming completeness of a quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

def originalD5AmbientOrbitCutoffLimit (i : K) (s : D5McKayUpperRing K) : Chart.Ring3 K :=
  fun e : Chart.Axis →₀ ℕ =>
    MvPowerSeries.coeff (R := K) e
      (originalD5AmbientOrbitCutoff K i s (Finsupp.weight originalD5AmbientOrbitWeight e))

theorem originalD5AmbientOrbitCutoff_coeff_eq_limit (i : K) (s : D5McKayUpperRing K)
    (e : Chart.Axis →₀ ℕ) {D : ℕ} (hD : Finsupp.weight originalD5AmbientOrbitWeight e ≤ D) :
    MvPowerSeries.coeff (R := K) e (originalD5AmbientOrbitCutoff K i s D) =
      MvPowerSeries.coeff (R := K) e (originalD5AmbientOrbitCutoffLimit K i s) :=
  (originalD5AmbientOrbitCutoff_coeff_stable K i s e le_rfl hD).symm

#print axioms originalD5AmbientOrbitCutoffLimit
#print axioms originalD5AmbientOrbitCutoff_coeff_eq_limit
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
