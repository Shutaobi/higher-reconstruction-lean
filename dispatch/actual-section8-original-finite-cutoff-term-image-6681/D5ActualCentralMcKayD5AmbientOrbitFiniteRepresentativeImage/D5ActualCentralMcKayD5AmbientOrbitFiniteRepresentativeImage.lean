import D5ActualCentralMcKayD5AmbientInvariantOrbitQuotRead
import D5ActualCentralMcKayD5OriginalInvariantSignedOrbitLift
import D5ActualCentralMcKayD5AmbientOrbitCutoff

/-! The same original quotient sends each finite ambient recurrence
representative to its literal signed orbit in the upper variables. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (monomial)
universe u
variable (K : Type u) [Field K]
local notation "q" => Ideal.Quotient.mk (originalD5DuValIdeal K)

theorem originalD5AmbientOrbitEvenLift_quot_read (i : K) (m k : ℕ) :
    q (originalD5AmbientOrbitEvenLift K i m k) = originalD5CentralOrbitEvenLift K i m k := by
  simp only [originalD5AmbientOrbitEvenLift, originalD5CentralOrbitEvenLift, map_mul, map_pow,
    originalD5AmbientOrbitU_quot_read, originalD5AmbientOrbitPlus_quot_read]

theorem originalD5AmbientOrbitOddLift_quot_read (i : K) (m k : ℕ) :
    q (originalD5AmbientOrbitOddLift K i m k) = originalD5CentralOrbitOddLift K i m k := by
  simp only [originalD5AmbientOrbitOddLift, originalD5CentralOrbitOddLift, map_mul, map_pow,
    originalD5AmbientOrbitU_quot_read, originalD5AmbientOrbitMinus_quot_read]

theorem originalD5AmbientOrbitPairRepresentative_image [CharZero K] (i : K) (hi : i ^ 2 = -1)
    (n k : ℕ) :
    originalD5McKayUpperAmbient K i (originalD5AmbientOrbitPairRepresentative K i n k) =
      monomial (originalD5UpperSixLeftExponent n k) (1 : K) +
        (-1 : K) ^ n • monomial (originalD5UpperSixRightExponent n k) (1 : K) := by
  unfold originalD5AmbientOrbitPairRepresentative
  split_ifs with h
  · have he : 2 * (n / 2) = n := by omega
    rw [originalD5McKayUpperAmbient_eq_quotientRead K i hi,
      originalD5AmbientOrbitEvenLift_quot_read, originalD5CentralOrbitEvenLift_read K i hi, he]
  · have ho : 2 * (n / 2) + 1 = n := by omega
    rw [originalD5McKayUpperAmbient_eq_quotientRead K i hi,
      originalD5AmbientOrbitOddLift_quot_read, originalD5CentralOrbitOddLift_read K i hi, ho]

theorem originalD5AmbientOrbitDiagonalRepresentative_image [CharZero K]
    (i : K) (hi : i ^ 2 = -1) (m : ℕ) :
    originalD5McKayUpperAmbient K i (originalD5AmbientOrbitU K ^ m) =
      monomial (originalD5UpperEvenDiagonalExponent m) (1 : K) := by
  rw [originalD5McKayUpperAmbient_eq_quotientRead K i hi, map_pow, originalD5AmbientOrbitU_quot_read]
  exact originalD5CentralOrbitEvenDiagonal_read K i hi m

#print axioms originalD5AmbientOrbitEvenLift_quot_read
#print axioms originalD5AmbientOrbitOddLift_quot_read
#print axioms originalD5AmbientOrbitPairRepresentative_image
#print axioms originalD5AmbientOrbitDiagonalRepresentative_image
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
