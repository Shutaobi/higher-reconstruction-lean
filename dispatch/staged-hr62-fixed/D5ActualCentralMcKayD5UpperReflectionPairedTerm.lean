import D5ActualCentralMcKayD5UpperFixedCoefficientOrbits

/-! The sum from one positive-step reflection pair is the literal
signed monomial pair times its left coefficient. There is no sum over
all exponents, and the diagonal is not counted as a pair. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open MvPowerSeries (monomial)
universe u
variable (K : Type u) [Field K]

theorem originalD5UpperReflection_positivePairedTerm (f : D5McKayUpperRing K)
    (hs : originalD5UpperReflection K f = f) (n k : ℕ) (hk : 0 < k) :
    originalD5UpperSixLeftExponent n k ≠ originalD5UpperSixRightExponent n k ∧
    MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n k) f •
        monomial (originalD5UpperSixLeftExponent n k) (1 : K) +
      MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent n k) f •
        monomial (originalD5UpperSixRightExponent n k) (1 : K) =
      MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n k) f •
        (monomial (originalD5UpperSixLeftExponent n k) (1 : K) +
          (-1 : K) ^ n • monomial (originalD5UpperSixRightExponent n k) (1 : K)) := by
  constructor
  · intro h
    have he : originalD5UpperSixLeftExponent n k false = originalD5UpperSixRightExponent n k false :=
      congrArg (fun e : Bool →₀ ℕ => e false) h
    have hn : n + 6 * k = n := by
      simpa [originalD5UpperSixLeftExponent, originalD5UpperSixRightExponent] using he
    omega
  · rw [smul_add, smul_smul, originalD5UpperReflection_pairCoefficient_right K f hs n k]

#print axioms originalD5UpperReflection_positivePairedTerm
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
