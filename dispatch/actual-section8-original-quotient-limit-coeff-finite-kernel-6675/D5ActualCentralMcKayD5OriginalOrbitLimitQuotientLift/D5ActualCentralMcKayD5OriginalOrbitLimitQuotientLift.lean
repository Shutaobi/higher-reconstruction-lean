import D5ActualCentralMcKayD5OriginalUpperCoeffLimit
import D5ActualCentralMcKayD5AmbientInvariantOrbitQuotRead

/-! The actual quotient class of the original ambient limit has the
same read at a given upper coefficient as all sufficient finite
cutoffs. This does not identify their eventual value with an input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

def originalD5McKayOrbitLimitQuotientLift (i : K) (s : D5McKayUpperRing K) : OriginalD5DuValRing K :=
  Ideal.Quotient.mk (originalD5DuValIdeal K) (originalD5AmbientOrbitCutoffLimit K i s)

theorem originalD5McKayOrbitLimitQuotientLift_read [CharZero K] (i : K) (hi : i ^ 2 = -1)
    (s : D5McKayUpperRing K) :
    originalD5DuValMcKayRead K i hi (originalD5McKayOrbitLimitQuotientLift K i s) =
      originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoffLimit K i s) :=
  (originalD5McKayUpperAmbient_eq_quotientRead K i hi (originalD5AmbientOrbitCutoffLimit K i s)).symm

theorem originalD5McKayOrbitLimitQuotientLift_coeff_eq_cutoff [CharZero K]
    (i : K) (hi : i ^ 2 = -1) (s : D5McKayUpperRing K) (e : Bool →₀ ℕ)
    {D : ℕ} (hD : originalD5McKayUpperCoeffCutoff K i e ≤ D) :
    MvPowerSeries.coeff (R := K) e
        (originalD5DuValMcKayRead K i hi (originalD5McKayOrbitLimitQuotientLift K i s)) =
      MvPowerSeries.coeff (R := K) e
        (originalD5McKayUpperAmbient K i (originalD5AmbientOrbitCutoff K i s D)) := by
  rw [originalD5McKayOrbitLimitQuotientLift_read K i hi s]
  exact originalD5McKayUpperAmbient_limit_coeff_eq_cutoff K i s e hD

#print axioms originalD5McKayOrbitLimitQuotientLift_read
#print axioms originalD5McKayOrbitLimitQuotientLift_coeff_eq_cutoff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
