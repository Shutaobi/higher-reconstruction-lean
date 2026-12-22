import D5GeoKMOriginalResidualAmbientPivotLocalization

/-! Only the adjacent third/fourth original residual pivot. The single
changing slot is j=2 (zero-based). The two denominators are the actual
q₃ and p₄, respectively, not the old dense product P_v. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

theorem namedNativeA34_changingSlots : changingSlots (2 : Fin 5) (3 : Fin 5) = ({2} : Finset (Fin 4)) := by
  decide

private theorem namedA34RightInterval_empty : rightInterval K (2 : Fin 5) (2 : Fin 5) = 1 := by
  change ((if (2 : Fin 5) < 0 ∧ (0 : Fin 5) ≤ 2 then ell K 0 else 1) *
    (if (2 : Fin 5) < 1 ∧ (1 : Fin 5) ≤ 2 then ell K 1 else 1) *
    (if (2 : Fin 5) < 2 ∧ (2 : Fin 5) ≤ 2 then ell K 2 else 1) *
    (if (2 : Fin 5) < 3 ∧ (3 : Fin 5) ≤ 2 then ell K 3 else 1) *
    (if (2 : Fin 5) < 4 ∧ (4 : Fin 5) ≤ 2 then ell K 4 else 1)) = 1
  simp (disch := decide) only [if_neg, mul_one]

private theorem namedA34StrictBetween_empty : strictBetween K (2 : Fin 5) (3 : Fin 5) = 1 := by
  change ((if (2 : Fin 5) < 0 ∧ (0 : Fin 5) < 3 then ell K 0 else 1) *
    (if (2 : Fin 5) < 1 ∧ (1 : Fin 5) < 3 then ell K 1 else 1) *
    (if (2 : Fin 5) < 2 ∧ (2 : Fin 5) < 3 then ell K 2 else 1) *
    (if (2 : Fin 5) < 3 ∧ (3 : Fin 5) < 3 then ell K 3 else 1) *
    (if (2 : Fin 5) < 4 ∧ (4 : Fin 5) < 3 then ell K 4 else 1)) = 1
  simp (disch := decide) only [if_neg, mul_one]

theorem namedNativeA34_third_switch_den :
    pivotSwitchDenominator K (2 : Fin 5) (changingSlots (2 : Fin 5) (3 : Fin 5)) = qAt K 2 := by
  have h : ¬ ((2 : Fin 4).castSucc < (2 : Fin 5)) := by decide
  rw [namedNativeA34_changingSlots, pivotSwitchDenominator, switchDenominator, Finset.prod_singleton,
    ambientResidualRead_X, projectiveValueAt, if_neg h]
  change qAt K 2 * eAtCoeff K 2 (rightInterval K 2 2) = qAt K 2
  rw [namedA34RightInterval_empty, map_one, mul_one]

theorem namedNativeA34_fourth_switch_den :
    pivotSwitchDenominator K (3 : Fin 5) (changingSlots (2 : Fin 5) (3 : Fin 5)) = pAt K 3 := by
  have h : (2 : Fin 4).castSucc < (3 : Fin 5) := by decide
  rw [namedNativeA34_changingSlots, pivotSwitchDenominator, switchDenominator, Finset.prod_singleton,
    ambientResidualRead_X, projectiveValueAt, if_pos h]
  change pAt K 3 * eAtCoeff K 3 (strictBetween K 2 3) = pAt K 3
  rw [namedA34StrictBetween_empty, map_one, mul_one]

#print axioms namedNativeA34_changingSlots
#print axioms namedNativeA34_third_switch_den
#print axioms namedNativeA34_fourth_switch_den

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
