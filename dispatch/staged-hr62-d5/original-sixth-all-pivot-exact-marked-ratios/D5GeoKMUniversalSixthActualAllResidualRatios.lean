import D5GeoKMUniversalSixthActualW4Reciprocal
import D5GeoKMOriginalResidualGraphTransition

/-!
Compare the four actual marked coordinates of the entire sixth chart on
the genuine common overlap with all five original residual pivots.
The verified graph transition already determines when a pivot reverses
a coordinate. The W4-to-sixth move reverses all four, and is tied to
the literal W4 ratio generator, not an arbitrary dense isomorphism.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual OriginalRatioAmbient
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

private theorem actualSixth_original_tail (j : Fin 4) :
    universalSixthOldWTail K j = gCoeff K (suffixAt K j.castSucc) := by
  change (∏ k ∈ universalSixthTailIndices j, gCoeff K (ell K k)) = _
  rw [← map_prod, universalSixthTailIndices, Finset.prod_filter, Fin.prod_univ_five]

private theorem actualSixth_W4_numerator_unit (j : Fin 4) :
    IsUnit (universalSixthOldWNumerator K j) := by
  by_cases h : j.val = 3
  · rw [universalSixthOldWNumerator, if_pos h]
    exact isUnit_of_mul_eq_one _ _ (universal_w4_old_dense_l5_unit K)
  · rw [universalSixthOldWNumerator, if_neg h]
    exact isUnit_of_mul_eq_one _ _ (universal_w4_old_dense_y_unit K)

private theorem actualSixth_original_anchor_cleared (j : Fin 4) :
    originalDenseRatioAt K (3 : Fin 5) j * universalSixthOldWNumerator K j =
      universalSixthOldWDenominator K j := by
  by_cases h : j.val = 3
  · have hnot : ¬ j.castSucc < (3 : Fin 5) := by
      change ¬ j.val < 3
      simp only [h, lt_self_iff_false, not_false_eq_true]
    have ht : gCoeff K (suffixAt K j.castSucc) = gCoeff K (ell K 4) := by
      have hj : j = (3 : Fin 4) := Fin.ext h
      subst j
      rw [← actualSixth_original_tail, universalSixthOldWTail, universalSixthTailIndices_3, Finset.prod_singleton]
    rw [originalDenseRatioAt, if_neg hnot, universalSixthOldWNumerator, if_pos h,
      universalSixthOldWDenominator, if_pos h, ← ht,
      mul_assoc, mul_comm (oldInvSuffix K j.castSucc), oldSuffixMulInv, mul_one]
  · have hj : j.castSucc < (3 : Fin 5) := by
      change j.val < 3
      have h4 := j.isLt
      omega
    rw [originalDenseRatioAt, if_pos hj, universalSixthOldWNumerator, if_neg h,
      universalSixthOldWDenominator, if_neg h, actualSixth_original_tail,
      mul_assoc, mul_comm (gInvY K), universal_w4_old_dense_y_unit, mul_one]

theorem actualSixth_anchor_is_original_fourth (j : Fin 4) :
    originalDenseRatioAt K (3 : Fin 5) j = w4DenseGammaVar K (universalSixthW4Slot j) := by
  apply (actualSixth_W4_numerator_unit K j).mul_right_cancel
  exact (actualSixth_original_anchor_cleared K j).trans
    (exactW4_slot_mul_sixth_original_numerator K j).symm

private theorem originalRatio_agrees_with_fourth_of_same_switch (r : Fin 5) (j : Fin 4)
    (h : j.castSucc < r ↔ j.castSucc < (3 : Fin 5)) :
    originalDenseRatioAt K r j = originalDenseRatioAt K (3 : Fin 5) j := by
  by_cases hr : j.castSucc < r
  · simp only [originalDenseRatioAt, if_pos hr, if_pos (h.mp hr)]
  · have h3 : ¬ j.castSucc < (3 : Fin 5) := fun hh => hr (h.mpr hh)
    simp only [originalDenseRatioAt, if_neg hr, if_neg h3]

private theorem originalRatio_mul_fourth_of_opposite_switch (r : Fin 5) (j : Fin 4)
    (h : ¬ (j.castSucc < r ↔ j.castSucc < (3 : Fin 5))) :
    originalDenseRatioAt K r j * originalDenseRatioAt K (3 : Fin 5) j = 1 := by
  by_cases hr : j.castSucc < r
  · have h3 : ¬ j.castSucc < (3 : Fin 5) := fun ht => h ⟨fun _ => ht, fun _ => hr⟩
    have hm : j ∈ changingSlots (3 : Fin 5) r :=
      (mem_changingSlots (3 : Fin 5) r j).mpr ⟨le_of_not_gt h3, hr⟩
    exact (mul_comm _ _).trans (original_graph_flip_read K (3 : Fin 5) r j hm)
  · have h3 : j.castSucc < (3 : Fin 5) := by
      by_contra hh
      exact h ⟨fun t => (hr t).elim, fun t => (hh t).elim⟩
    have hm : j ∈ changingSlots r (3 : Fin 5) :=
      (mem_changingSlots r (3 : Fin 5) j).mpr ⟨le_of_not_gt hr, h3⟩
    exact original_graph_flip_read K r (3 : Fin 5) j hm

/-- A pivot using W4's frame has the reciprocal of the sixth reading. -/
theorem actualSixth_each_original_ratio_reciprocal (r : Fin 5) (j : Fin 4)
    (h : j.castSucc < r ↔ j.castSucc < (3 : Fin 5)) :
    universalOldVDenseToSixth K (residualDenseSigma K r (projectiveValueAt K r j)) *
      oldUPrincipalVRead K (universalSixthGraphRatio K j) = 1 := by
  rw [residualDenseSigma_oldRatio, originalRatio_agrees_with_fourth_of_same_switch K r j h,
    actualSixth_anchor_is_original_fourth]
  exact actualUniversalSixth_W4_ratio_reciprocal K j

/-- A pivot opposite to W4 uses the sixth frame itself on the overlap. -/
theorem actualSixth_each_original_ratio_equal (r : Fin 5) (j : Fin 4)
    (h : ¬ (j.castSucc < r ↔ j.castSucc < (3 : Fin 5))) :
    universalOldVDenseToSixth K (residualDenseSigma K r (projectiveValueAt K r j)) =
      oldUPrincipalVRead K (universalSixthGraphRatio K j) := by
  let F := universalOldVDenseToSixth K
  let g := oldUPrincipalVRead K (universalSixthGraphRatio K j)
  let b := F (originalDenseRatioAt K (3 : Fin 5) j)
  have hb : b * g = 1 := by
    change F (originalDenseRatioAt K (3 : Fin 5) j) * g = 1
    rw [actualSixth_anchor_is_original_fourth]
    exact actualUniversalSixth_W4_ratio_reciprocal K j
  rw [residualDenseSigma_oldRatio]
  apply (isUnit_of_mul_eq_one b g hb).mul_right_cancel
  calc
    F (originalDenseRatioAt K r j) * b = 1 := by
      change F (originalDenseRatioAt K r j) * F (originalDenseRatioAt K (3 : Fin 5) j) = 1
      rw [← map_mul, originalRatio_mul_fourth_of_opposite_switch K r j h, map_one]
    _ = g * b := hb.symm.trans (mul_comm _ _)

#print axioms actualSixth_anchor_is_original_fourth
#print axioms actualSixth_each_original_ratio_reciprocal
#print axioms actualSixth_each_original_ratio_equal

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
