import D5ActualCentralMcKayD5UpperSixExponentNormalForm

/-! Total degree and orientation on the literal Bool-exponents of the
original upper series. No finite cutoff or summation is assumed. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation

def originalD5UpperTotalDegree (e : Bool →₀ ℕ) : ℕ := e false + e true

noncomputable def originalD5UpperEvenDiagonalExponent (m : ℕ) : Bool →₀ ℕ :=
  originalD5UpperSixLeftExponent (2 * m) 0

@[simp] theorem originalD5UpperSixLeftExponent_false (n k : ℕ) :
    originalD5UpperSixLeftExponent n k false = n + 6 * k := by
  simp [originalD5UpperSixLeftExponent]

@[simp] theorem originalD5UpperSixLeftExponent_true (n k : ℕ) :
    originalD5UpperSixLeftExponent n k true = n := by
  simp [originalD5UpperSixLeftExponent]

@[simp] theorem originalD5UpperSixRightExponent_false (n k : ℕ) :
    originalD5UpperSixRightExponent n k false = n := by
  simp [originalD5UpperSixRightExponent]

@[simp] theorem originalD5UpperSixRightExponent_true (n k : ℕ) :
    originalD5UpperSixRightExponent n k true = n + 6 * k := by
  simp [originalD5UpperSixRightExponent]

theorem originalD5UpperSixLeftExponent_totalDegree (n k : ℕ) :
    originalD5UpperTotalDegree (originalD5UpperSixLeftExponent n k) = 2 * n + 6 * k := by
  simp only [originalD5UpperTotalDegree, originalD5UpperSixLeftExponent_false,
    originalD5UpperSixLeftExponent_true]
  omega

theorem originalD5UpperSixRightExponent_totalDegree (n k : ℕ) :
    originalD5UpperTotalDegree (originalD5UpperSixRightExponent n k) = 2 * n + 6 * k := by
  simp only [originalD5UpperTotalDegree, originalD5UpperSixRightExponent_false,
    originalD5UpperSixRightExponent_true]
  omega

theorem originalD5UpperEvenDiagonalExponent_totalDegree (m : ℕ) :
    originalD5UpperTotalDegree (originalD5UpperEvenDiagonalExponent m) = 4 * m := by
  rw [originalD5UpperEvenDiagonalExponent, originalD5UpperSixLeftExponent_totalDegree]
  omega

theorem originalD5UpperEvenDiagonalExponent_axes (m : ℕ) :
    originalD5UpperEvenDiagonalExponent m false = originalD5UpperEvenDiagonalExponent m true := by
  simp [originalD5UpperEvenDiagonalExponent]

theorem originalD5UpperSixLeftExponent_orientation (n k : ℕ) (hk : 0 < k) :
    originalD5UpperSixLeftExponent n k true < originalD5UpperSixLeftExponent n k false := by
  rw [originalD5UpperSixLeftExponent_true, originalD5UpperSixLeftExponent_false]
  omega

theorem originalD5UpperSixRightExponent_orientation (n k : ℕ) (hk : 0 < k) :
    originalD5UpperSixRightExponent n k false < originalD5UpperSixRightExponent n k true := by
  rw [originalD5UpperSixRightExponent_false, originalD5UpperSixRightExponent_true]
  omega

#print axioms originalD5UpperSixLeftExponent_totalDegree
#print axioms originalD5UpperSixRightExponent_totalDegree
#print axioms originalD5UpperEvenDiagonalExponent_totalDegree
#print axioms originalD5UpperEvenDiagonalExponent_axes
#print axioms originalD5UpperSixLeftExponent_orientation
#print axioms originalD5UpperSixRightExponent_orientation
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
