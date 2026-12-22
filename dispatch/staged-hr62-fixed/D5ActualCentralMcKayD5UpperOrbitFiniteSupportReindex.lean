import D5ActualCentralMcKayD5UpperOrbitFiniteActiveSums
import D5ActualCentralMcKayD5UpperOrbitFiniteSupport

/-! Reindex the original three finite active sums by their literal
exponent addresses. The injectivity of all three is already checked
on the same Bool coordinates. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open scoped BigOperators
universe u
variable (K : Type u) [Field K]
local notation "U" => D5McKayUpperRing K

theorem originalD5UpperDiagonalActive_sum_support (s : U) (D : ℕ) :
    (∑ m ∈ originalD5UpperActiveDiagonal K s D,
      originalD5UpperCoeffMonomial K s (originalD5UpperEvenDiagonalExponent m)) =
    ∑ e ∈ originalD5UpperDiagonalSupport K s D, originalD5UpperCoeffMonomial K s e := by
  classical
  symm
  unfold originalD5UpperDiagonalSupport
  apply Finset.sum_image
  intro m _ n _ h
  exact originalD5UpperEvenDiagonalExponent_injective h

theorem originalD5UpperPairActive_left_sum_support (s : U) (D : ℕ) :
    (∑ p ∈ originalD5UpperActivePair K s D,
      originalD5UpperCoeffMonomial K s (originalD5UpperSixLeftExponent p.1 p.2)) =
    ∑ e ∈ originalD5UpperLeftSupport K s D, originalD5UpperCoeffMonomial K s e := by
  classical
  symm
  unfold originalD5UpperLeftSupport
  apply Finset.sum_image
  intro p _ q _ h
  exact originalD5UpperSixLeftAddress_injective h

theorem originalD5UpperPairActive_right_sum_support (s : U) (D : ℕ) :
    (∑ p ∈ originalD5UpperActivePair K s D,
      originalD5UpperCoeffMonomial K s (originalD5UpperSixRightExponent p.1 p.2)) =
    ∑ e ∈ originalD5UpperRightSupport K s D, originalD5UpperCoeffMonomial K s e := by
  classical
  symm
  unfold originalD5UpperRightSupport
  apply Finset.sum_image
  intro p _ q _ h
  exact originalD5UpperSixRightAddress_injective h

#print axioms originalD5UpperDiagonalActive_sum_support
#print axioms originalD5UpperPairActive_left_sum_support
#print axioms originalD5UpperPairActive_right_sum_support
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
