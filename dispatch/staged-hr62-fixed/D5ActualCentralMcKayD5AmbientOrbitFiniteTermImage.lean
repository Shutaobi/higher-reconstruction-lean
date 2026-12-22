import D5ActualCentralMcKayD5AmbientOrbitFiniteRepresentativeImage
import D5ActualCentralMcKayD5OriginalSpinRead
import D5ActualCentralMcKayD5UpperFixedCoefficientOrbits

/-! Read the actual scalar-weighted finite cutoff terms as the original
upper monomials. For a reflection-fixed input the right coefficient
is its literal reflected coefficient, using the same left index. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (C monomial)
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K

private theorem originalD5McKayUpper_C_mul_monomialOne (a : K) (e : Bool →₀ ℕ) :
    (C a : U) * monomial e 1 = monomial e a :=
  (MvPowerSeries.monomial_mul_monomial (0 : Bool →₀ ℕ) e a (1 : K)).trans
    (by rw [zero_add, mul_one])

private theorem originalD5McKayUpper_C_mul_signed_monomialOne (a z : K) (e : Bool →₀ ℕ) :
    (C a : U) * (z • monomial e 1) = monomial e (a * z) := by
  rw [MvPowerSeries.smul_eq_C_mul, ← mul_assoc,
    ← (MvPowerSeries.C (σ := Bool) (R := K)).map_mul, originalD5McKayUpper_C_mul_monomialOne]

theorem originalD5McKayUpperAmbient_C_read [CharZero K] (i : K) (hi : i ^ 2 = -1) (a : K) :
    originalD5McKayUpperAmbient K i (C a) = (C a : U) :=
  (originalD5McKayUpperAmbient_eq_quotientRead K i hi (C a)).trans
    (originalD5DuValMcKayRead_const K i hi a)

theorem originalD5AmbientOrbitDiagonalTerm_image [CharZero K] (i : K) (hi : i ^ 2 = -1)
    (s : U) (m : ℕ) :
    originalD5McKayUpperAmbient K i (originalD5AmbientOrbitDiagonalTerm K s m) =
      monomial (originalD5UpperEvenDiagonalExponent m)
        (MvPowerSeries.coeff (R := K) (originalD5UpperEvenDiagonalExponent m) s) := by
  rw [originalD5AmbientOrbitDiagonalTerm, map_mul, originalD5McKayUpperAmbient_C_read K i hi,
    originalD5AmbientOrbitDiagonalRepresentative_image K i hi, originalD5McKayUpper_C_mul_monomialOne]

theorem originalD5AmbientOrbitPairTerm_image [CharZero K] (i : K) (hi : i ^ 2 = -1)
    (s : U) (hs : originalD5UpperReflection K s = s) (p : ℕ × ℕ) :
    originalD5McKayUpperAmbient K i (originalD5AmbientOrbitPairTerm K i s p) =
      monomial (originalD5UpperSixLeftExponent p.1 p.2)
        (MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent p.1 p.2) s) +
      monomial (originalD5UpperSixRightExponent p.1 p.2)
        (MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent p.1 p.2) s) := by
  rw [originalD5AmbientOrbitPairTerm, map_mul, originalD5McKayUpperAmbient_C_read K i hi,
    originalD5AmbientOrbitPairRepresentative_image K i hi, mul_add,
    originalD5McKayUpper_C_mul_monomialOne, originalD5McKayUpper_C_mul_signed_monomialOne,
    originalD5UpperReflection_pairCoefficient_right K s hs p.1 p.2]

#print axioms originalD5McKayUpperAmbient_C_read
#print axioms originalD5AmbientOrbitDiagonalTerm_image
#print axioms originalD5AmbientOrbitPairTerm_image
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
