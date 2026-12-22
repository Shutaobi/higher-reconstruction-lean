import D5ActualCentralMcKayD5UpperOrbitActiveIndices

/-! The original cutoff sums can discard precisely the zero
coefficients. A right pair read discards the same indices as its left
representative, not a separately chosen support. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K

def originalD5UpperCoeffMonomial (s : U) (e : Bool →₀ ℕ) : U :=
  MvPowerSeries.monomial e (MvPowerSeries.coeff (R := K) e s)

theorem originalD5UpperDiagonalThrough_sum_active (s : U) (D : ℕ) :
    (∑ m ∈ originalD5UpperDiagonalThrough D,
      originalD5UpperCoeffMonomial K s (originalD5UpperEvenDiagonalExponent m)) =
    ∑ m ∈ originalD5UpperActiveDiagonal K s D,
      originalD5UpperCoeffMonomial K s (originalD5UpperEvenDiagonalExponent m) := by
  symm
  apply Finset.sum_subset
  · intro m hm
    exact ((originalD5UpperActiveDiagonal_mem K s D m).1 hm).1
  · intro m hm hnot
    have hz : MvPowerSeries.coeff (R := K) (originalD5UpperEvenDiagonalExponent m) s = 0 := by
      by_contra h
      exact hnot ((originalD5UpperActiveDiagonal_mem K s D m).2 ⟨hm, h⟩)
    simp only [originalD5UpperCoeffMonomial, hz, map_zero]

private theorem originalD5UpperOrbitPair_nonactive_coeff_zero (s : U) (D : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ originalD5UpperPairThrough D) (hnot : p ∉ originalD5UpperActivePair K s D) :
    MvPowerSeries.coeff (R := K) (originalD5UpperSixLeftExponent p.1 p.2) s = 0 := by
  by_contra h
  exact hnot ((originalD5UpperActivePair_mem K s D p).2 ⟨hp, h⟩)

theorem originalD5UpperPairThrough_left_sum_active (s : U) (D : ℕ) :
    (∑ p ∈ originalD5UpperPairThrough D,
      originalD5UpperCoeffMonomial K s (originalD5UpperSixLeftExponent p.1 p.2)) =
    ∑ p ∈ originalD5UpperActivePair K s D,
      originalD5UpperCoeffMonomial K s (originalD5UpperSixLeftExponent p.1 p.2) := by
  symm
  apply Finset.sum_subset
  · intro p hp
    exact ((originalD5UpperActivePair_mem K s D p).1 hp).1
  · intro p hp hnot
    simp only [originalD5UpperCoeffMonomial, originalD5UpperOrbitPair_nonactive_coeff_zero K s D p hp hnot,
      map_zero]

theorem originalD5UpperPairThrough_right_sum_active (s : U) (hs : originalD5UpperReflection K s = s)
    (D : ℕ) :
    (∑ p ∈ originalD5UpperPairThrough D,
      originalD5UpperCoeffMonomial K s (originalD5UpperSixRightExponent p.1 p.2)) =
    ∑ p ∈ originalD5UpperActivePair K s D,
      originalD5UpperCoeffMonomial K s (originalD5UpperSixRightExponent p.1 p.2) := by
  symm
  apply Finset.sum_subset
  · intro p hp
    exact ((originalD5UpperActivePair_mem K s D p).1 hp).1
  · intro p hp hnot
    have hz : MvPowerSeries.coeff (R := K) (originalD5UpperSixRightExponent p.1 p.2) s = 0 := by
      by_contra h
      exact ((originalD5UpperReflection_rightCoeff_ne_zero_iff K s hs p.1 p.2).1 h)
        (originalD5UpperOrbitPair_nonactive_coeff_zero K s D p hp hnot)
    simp only [originalD5UpperCoeffMonomial, hz, map_zero]

#print axioms originalD5UpperDiagonalThrough_sum_active
#print axioms originalD5UpperPairThrough_left_sum_active
#print axioms originalD5UpperPairThrough_right_sum_active
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
end
