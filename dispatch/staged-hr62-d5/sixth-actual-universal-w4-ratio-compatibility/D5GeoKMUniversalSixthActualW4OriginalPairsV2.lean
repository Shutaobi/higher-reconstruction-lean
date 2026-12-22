import D5GeoKMUniversalSixthActualGraphRatios
import D5GeoKMUniversalSixthActualReciprocalMaps

/-! Read the original four projective pairs on the already proved
old W₄ dense model. The W₄ frame has the opposite ratio in each
factor from the regular sixth global frame; no new old graph is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem universalSixthTailIndices_0 : universalSixthTailIndices (0 : Fin 4) = {1, 2, 3, 4} := by decide
theorem universalSixthTailIndices_1 : universalSixthTailIndices (1 : Fin 4) = {2, 3, 4} := by decide
theorem universalSixthTailIndices_2 : universalSixthTailIndices (2 : Fin 4) = {3, 4} := by decide
theorem universalSixthTailIndices_3 : universalSixthTailIndices (3 : Fin 4) = {4} := by decide

def universalSixthW4Slot (j : Fin 4) : OldVar :=
  if j.val = 0 then .xi1 else if j.val = 1 then .xi2 else if j.val = 2 then .xi3 else .eta4

def universalSixthOldWTail (j : Fin 4) : OldVDense K :=
  ∏ k ∈ universalSixthTailIndices j, gCoeff K (ell K k)

def universalSixthOldWNumerator (j : Fin 4) : OldVDense K :=
  if j.val = 3 then gCoeff K (ell K 4) else gY K

def universalSixthOldWDenominator (j : Fin 4) : OldVDense K :=
  if j.val = 3 then gY K else universalSixthOldWTail K j

private def universalSixthOldWInvNum (j : Fin 4) : OldVDense K :=
  if j.val = 3 then gInvL5 K else gInvY K

private theorem exactW4_slot_formula (j : Fin 4) :
    w4DenseGammaVar K (universalSixthW4Slot j) =
      universalSixthOldWDenominator K j * universalSixthOldWInvNum K j := by
  fin_cases j
  · change w4DenseGammaVar K .xi1 = universalSixthOldWTail K (0 : Fin 4) * gInvY K
    rw [universalSixthOldWTail, universalSixthTailIndices_0]
    simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, w4DenseGammaVar]
    change gCoeff K (ell K 1) * gCoeff K (ell K 2) * gCoeff K (ell K 3) * gCoeff K (ell K 4) *
      gInvY K = _
    ac_rfl
  · change w4DenseGammaVar K .xi2 = universalSixthOldWTail K (1 : Fin 4) * gInvY K
    rw [universalSixthOldWTail, universalSixthTailIndices_1]
    simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, w4DenseGammaVar]
    change gCoeff K (ell K 2) * gCoeff K (ell K 3) * gCoeff K (ell K 4) * gInvY K = _
    ac_rfl
  · change w4DenseGammaVar K .xi3 = universalSixthOldWTail K (2 : Fin 4) * gInvY K
    rw [universalSixthOldWTail, universalSixthTailIndices_2]
    simp (disch := decide) only [Finset.prod_insert, Finset.prod_singleton, w4DenseGammaVar] <;> rfl
  · rfl

private theorem exactW4_invNum_mul_num (j : Fin 4) :
    universalSixthOldWInvNum K j * universalSixthOldWNumerator K j = 1 := by
  by_cases hj : j.val = 3
  · rw [universalSixthOldWInvNum, if_pos hj, universalSixthOldWNumerator, if_pos hj, mul_comm]
    exact universal_w4_old_dense_l5_unit K
  · rw [universalSixthOldWInvNum, if_neg hj, universalSixthOldWNumerator, if_neg hj, mul_comm]
    exact universal_w4_old_dense_y_unit K

theorem exactW4_slot_mul_sixth_original_numerator (j : Fin 4) :
    w4DenseGammaVar K (universalSixthW4Slot j) * universalSixthOldWNumerator K j =
      universalSixthOldWDenominator K j := by
  rw [exactW4_slot_formula, mul_assoc, exactW4_invNum_mul_num, mul_one]

theorem universalOldVDenseToSixth_WTail (j : Fin 4) :
    universalOldVDenseToSixth K (universalSixthOldWTail K j) =
      universalSixthVReciprocal K ^ (universalSixthTailIndices j).card *
        universalSixthBaseRead K (universalSixthTail K j) := by
  simp only [universalSixthOldWTail, universalSixthTail, map_prod,
    universalOldVDenseToSixth_Cartan, universalOldVCartanToSixth_ell]
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem universalOldVDenseToSixth_Y :
    universalOldVDenseToSixth K (gY K) = universalOldVYOnSixth K := by
  change universalOldVDenseToSixth K (oldVOpen K (oldVY K)) = _
  rw [universalOldVDenseToSixth_read, universalOldVToSixth_Y]

#print axioms exactW4_slot_mul_sixth_original_numerator
#print axioms universalOldVDenseToSixth_WTail
#print axioms universalOldVDenseToSixth_Y

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
