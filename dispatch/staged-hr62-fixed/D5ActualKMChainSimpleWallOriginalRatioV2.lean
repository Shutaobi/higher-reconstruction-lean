import D5ActualKMChainSimpleWallAffineLines
import D5GeoKMUniversalResidualRatioValues

/-! The very same original jth marked projective ratio on the two
actual wall lines, in its reciprocal standard orientations. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem originalRightInterval_literal (r j : Fin 5) :
    rightInterval K r j =
      (if r < 0 ∧ 0 ≤ j then ell K 0 else 1) * (if r < 1 ∧ 1 ≤ j then ell K 1 else 1) *
      (if r < 2 ∧ 2 ≤ j then ell K 2 else 1) * (if r < 3 ∧ 3 ≤ j then ell K 3 else 1) *
      (if r < 4 ∧ 4 ≤ j then ell K 4 else 1) := rfl

private theorem originalStrictBetween_literal (r j : Fin 5) :
    strictBetween K r j =
      (if r < 0 ∧ 0 < j then ell K 0 else 1) * (if r < 1 ∧ 1 < j then ell K 1 else 1) *
      (if r < 2 ∧ 2 < j then ell K 2 else 1) * (if r < 3 ∧ 3 < j then ell K 3 else 1) *
      (if r < 4 ∧ 4 < j then ell K 4 else 1) := rfl

private theorem originalRightInterval_self (j : Fin 4) :
    rightInterval K j.castSucc j.castSucc = 1 := by
  simp only [originalRightInterval_literal]
  fin_cases j <;> simp (disch := decide)

private theorem originalStrictBetween_adjacent (j : Fin 4) :
    strictBetween K j.castSucc j.succ = 1 := by
  simp only [originalStrictBetween_literal]
  fin_cases j <;> simp (disch := decide)

theorem actualKMChainSimpleWall_left_ratio (j : Fin 4) :
    actualKMChainSimpleWallPivotRead K j false (projectiveValueAt K j.castSucc j) = Polynomial.X := by
  rw [projectiveValueAt, if_neg (lt_irrefl _), originalRightInterval_self, map_one, mul_one]
  simpa [actualKMChainSimpleWallPivotVariable] using actualKMChainSimpleWallPivotRead_q K j false

theorem actualKMChainSimpleWall_right_ratio (j : Fin 4) :
    actualKMChainSimpleWallPivotRead K j true (projectiveValueAt K j.succ j) = Polynomial.X := by
  rw [projectiveValueAt, if_pos (Fin.castSucc_lt_succ j), originalStrictBetween_adjacent, map_one, mul_one]
  simpa [actualKMChainSimpleWallPivotVariable] using actualKMChainSimpleWallPivotRead_p K j true

theorem actualKMChainSimpleWall_left_projective (j : Fin 4) :
    actualKMChainSimpleWallPivotRead K j false (originalUAt K j.castSucc j) = Polynomial.X ∧
      actualKMChainSimpleWallPivotRead K j false (originalVAt K j.castSucc j) = 1 := by
  constructor
  · rw [originalUAt, if_neg (lt_irrefl _)]
    exact actualKMChainSimpleWall_left_ratio K j
  · rw [originalVAt, if_neg (lt_irrefl _), map_one]

theorem actualKMChainSimpleWall_right_projective (j : Fin 4) :
    actualKMChainSimpleWallPivotRead K j true (originalUAt K j.succ j) = 1 ∧
      actualKMChainSimpleWallPivotRead K j true (originalVAt K j.succ j) = Polynomial.X := by
  constructor
  · rw [originalUAt, if_pos (Fin.castSucc_lt_succ j), map_one]
  · rw [originalVAt, if_pos (Fin.castSucc_lt_succ j)]
    exact actualKMChainSimpleWall_right_ratio K j

#print axioms actualKMChainSimpleWall_left_ratio
#print axioms actualKMChainSimpleWall_right_ratio
#print axioms actualKMChainSimpleWall_left_projective
#print axioms actualKMChainSimpleWall_right_projective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
