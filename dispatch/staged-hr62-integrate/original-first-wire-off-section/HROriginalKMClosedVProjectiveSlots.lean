import HROriginalKMClosedVSpecializationRatio

/-! Every genuine projective coordinate of a V pivot on the closed
Weyl base. These are the actual residual projective coordinates, not
a normalized transition introduced after taking the fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

private theorem closedVSlotFactor (r j : Fin 5) (H : Prop) [Decidable H] :
    closedVPivotSpecialize K r (eAtCoeff K r (if H then ell K j else 1)) =
      if H then closedVv K else 1 := by
  by_cases h : H
  · rw [if_pos h, if_pos h]
    exact closedVPivotSpecialize_ell K r j
  · simp only [if_neg h, map_one]

theorem closedVPivotSpecialize_between (r j : Fin 5) :
    closedVPivotSpecialize K r (eAtCoeff K r (strictBetween K j r)) =
      closedVv K ^ (r.val - (j.val + 1)) := by
  change closedVPivotSpecialize K r (eAtCoeff K r
    ((if j < (0 : Fin 5) ∧ (0 : Fin 5) < r then ell K 0 else 1) *
     (if j < (1 : Fin 5) ∧ (1 : Fin 5) < r then ell K 1 else 1) *
     (if j < (2 : Fin 5) ∧ (2 : Fin 5) < r then ell K 2 else 1) *
     (if j < (3 : Fin 5) ∧ (3 : Fin 5) < r then ell K 3 else 1) *
     (if j < (4 : Fin 5) ∧ (4 : Fin 5) < r then ell K 4 else 1))) = _
  simp only [map_mul, closedVSlotFactor]
  fin_cases r <;> fin_cases j <;> simp (disch := decide) <;> ring

theorem closedVPivotSpecialize_interval (r j : Fin 5) :
    closedVPivotSpecialize K r (eAtCoeff K r (rightInterval K r j)) =
      closedVv K ^ (j.val - r.val) := by
  change closedVPivotSpecialize K r (eAtCoeff K r
    ((if r < (0 : Fin 5) ∧ (0 : Fin 5) ≤ j then ell K 0 else 1) *
     (if r < (1 : Fin 5) ∧ (1 : Fin 5) ≤ j then ell K 1 else 1) *
     (if r < (2 : Fin 5) ∧ (2 : Fin 5) ≤ j then ell K 2 else 1) *
     (if r < (3 : Fin 5) ∧ (3 : Fin 5) ≤ j then ell K 3 else 1) *
     (if r < (4 : Fin 5) ∧ (4 : Fin 5) ≤ j then ell K 4 else 1))) = _
  simp only [map_mul, closedVSlotFactor]
  fin_cases r <;> fin_cases j <;> simp (disch := decide) <;> ring

theorem closedVPivotSpecialize_projective (r : Fin 5) (j : Fin 4) :
    closedVPivotSpecialize K r (projectiveValueAt K r j) =
      if j.castSucc < r then closedVp K * closedVv K ^ (r.val - (j.val + 1))
      else closedVq K * closedVv K ^ (j.val - r.val) := by
  by_cases h : j.castSucc < r
  · simp only [projectiveValueAt, if_pos h, map_mul, pAt, closedVPivotSpecialize_PQ,
      closedVPivotSpecialize_between, closedVp, Fin.val_castSucc]
  · simp only [projectiveValueAt, if_neg h, map_mul, qAt, closedVPivotSpecialize_PQ,
      closedVPivotSpecialize_interval, closedVq, Fin.val_castSucc]

#print axioms closedVPivotSpecialize_between
#print axioms closedVPivotSpecialize_interval
#print axioms closedVPivotSpecialize_projective
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
