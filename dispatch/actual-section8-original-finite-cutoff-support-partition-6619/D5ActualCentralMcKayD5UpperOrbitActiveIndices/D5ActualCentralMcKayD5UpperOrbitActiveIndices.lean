import D5ActualCentralMcKayD5UpperOrbitBoundedIndices
import D5ActualCentralMcKayD5UpperOrbitDegree
import D5ActualCentralMcKayD5UpperFixedCoefficientOrbits

/-! Filter the finite cutoff by the actual nonzero coefficients.
Only the left coefficient indexes each two-element orbit; the right
member is nonzero exactly when that left member is nonzero. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]

def originalD5UpperActiveDiagonal (f : D5McKayUpperRing K) (D : ℕ) : Finset ℕ := by
  classical
  exact (originalD5UpperDiagonalThrough D).filter
    (fun m => MvPowerSeries.coeff (R := K) (originalD5UpperEvenDiagonalExponent m) f ≠ 0)

def originalD5UpperActivePair (f : D5McKayUpperRing K) (D : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (originalD5UpperPairThrough D).filter
    (fun p => MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent p.1 p.2) f ≠ 0)

theorem originalD5UpperActiveDiagonal_mem (f : D5McKayUpperRing K) (D m : ℕ) :
    m ∈ originalD5UpperActiveDiagonal K f D ↔
      m ∈ originalD5UpperDiagonalThrough D ∧
        MvPowerSeries.coeff (R := K) (originalD5UpperEvenDiagonalExponent m) f ≠ 0 := by
  classical
  simp only [originalD5UpperActiveDiagonal, Finset.mem_filter]

theorem originalD5UpperActivePair_mem (f : D5McKayUpperRing K) (D : ℕ) (p : ℕ × ℕ) :
    p ∈ originalD5UpperActivePair K f D ↔
      p ∈ originalD5UpperPairThrough D ∧
        MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent p.1 p.2) f ≠ 0 := by
  classical
  simp only [originalD5UpperActivePair, Finset.mem_filter]

theorem originalD5UpperReflection_rightCoeff_ne_zero_iff (f : D5McKayUpperRing K)
    (hs : originalD5UpperReflection K f = f) (n k : ℕ) :
    MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent n k) f ≠ 0 ↔
      MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent n k) f ≠ 0 := by
  rw [originalD5UpperReflection_pairCoefficient_right K f hs n k]
  constructor
  · intro h hz
    apply h
    rw [hz, zero_mul]
  · intro h
    exact mul_ne_zero h (pow_ne_zero _ (by simp))

#print axioms originalD5UpperActiveDiagonal_mem
#print axioms originalD5UpperActivePair_mem
#print axioms originalD5UpperReflection_rightCoeff_ne_zero_iff
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
