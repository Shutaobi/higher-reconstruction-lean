import HROriginalKMClosedVReducedBranchDenominators

/-! Exact denominator values on the translated q₂=1 branch.
The V₂–V₃ overlap is its entire affine line, while all of the
other nonidentical V charts meet it on the same punctured line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def closedVTranslatedTwoExp (s : Fin 5) : ℕ :=
  match s.val with
  | 0 => 3
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | _ => 1

private def closedVTranslatedTwoSlotExp (j : Fin 4) : ℕ :=
  match j.val with
  | 0 => 2
  | 1 => 1
  | 2 => 0
  | _ => 1

private theorem translatedTwo_axis_q : closedVAxisRead K true 1 (closedVq K) = 1 := by
  change closedVAxisRead K true 1 (MvPolynomial.X true) = _
  rw [closedVAxisRead_selected, map_one]

theorem closedVTranslatedTwo_axis_v : closedVAxisRead K true 1 (closedVv K) = Polynomial.X := by
  rw [closedVv, map_mul, translatedTwo_axis_q, mul_one]
  exact closedVAxisRead_other K true 1

private theorem closedVTranslatedTwoSlot_read (j : Fin 4) :
    closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (projectiveValueAt K 2 j)) =
      (Polynomial.X : Polynomial K) ^ closedVTranslatedTwoSlotExp j := by
  have hP : closedVAxisRead K true 1 (closedVp K) = Polynomial.X := closedVAxisRead_other K true 1
  fin_cases j
  · change closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (projectiveValueAt K 2 (0 : Fin 4))) =
      (Polynomial.X : Polynomial K)^2
    rw [closedVPivotSpecialize_projective, if_pos (by decide : (0 : Fin 4).castSucc < (2 : Fin 5)),
      map_mul, map_pow, hP, closedVTranslatedTwo_axis_v]
    change (Polynomial.X : Polynomial K) * Polynomial.X^1 = Polynomial.X^2
    rw [← pow_succ']
  · change closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (projectiveValueAt K 2 (1 : Fin 4))) =
      (Polynomial.X : Polynomial K)^1
    rw [closedVPivotSpecialize_projective, if_pos (by decide : (1 : Fin 4).castSucc < (2 : Fin 5)),
      map_mul, map_pow, hP, closedVTranslatedTwo_axis_v]
    change (Polynomial.X : Polynomial K) * Polynomial.X^0 = Polynomial.X^1
    rw [← pow_succ']
  · change closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (projectiveValueAt K 2 (2 : Fin 4))) =
      (Polynomial.X : Polynomial K)^0
    rw [closedVPivotSpecialize_projective, if_neg (by decide : ¬ (2 : Fin 4).castSucc < (2 : Fin 5)),
      map_mul, map_pow, translatedTwo_axis_q, closedVTranslatedTwo_axis_v, one_mul]
    rfl
  · change closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (projectiveValueAt K 2 (3 : Fin 4))) =
      (Polynomial.X : Polynomial K)^1
    rw [closedVPivotSpecialize_projective, if_neg (by decide : ¬ (3 : Fin 4).castSucc < (2 : Fin 5)),
      map_mul, map_pow, translatedTwo_axis_q, closedVTranslatedTwo_axis_v, one_mul]
    rfl

theorem closedVTranslatedTwo_VDen_table (s : Fin 5) :
    closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (pivotSwitchDenominator K 2 (slotBand 2 s))) =
      (Polynomial.X : Polynomial K) ^ closedVTranslatedTwoExp s := by
  rw [closedVSwitchDen_specialize, map_prod]
  simp only [closedVTranslatedTwoSlot_read]
  fin_cases s
  · change (∏ x ∈ slotBand (2 : Fin 5) 0, (Polynomial.X : Polynomial K)^closedVTranslatedTwoSlotExp x) =
      Polynomial.X^3
    have h : slotBand (2 : Fin 5) 0 = ({0,1} : Finset (Fin 4)) := by decide
    rw [h, Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))), Finset.prod_singleton]
    change (Polynomial.X : Polynomial K)^2 * Polynomial.X^1 = Polynomial.X^3
    rw [← pow_add]
  · change (∏ x ∈ slotBand (2 : Fin 5) 1, (Polynomial.X : Polynomial K)^closedVTranslatedTwoSlotExp x) =
      Polynomial.X^1
    have h : slotBand (2 : Fin 5) 1 = ({1} : Finset (Fin 4)) := by decide
    rw [h, Finset.prod_singleton]; rfl
  · change (∏ x ∈ slotBand (2 : Fin 5) 2, (Polynomial.X : Polynomial K)^closedVTranslatedTwoSlotExp x) =
      Polynomial.X^0
    rw [slotBand_self, Finset.prod_empty]
    change (1 : Polynomial K) = Polynomial.X^0
    rw [pow_zero]
  · change (∏ x ∈ slotBand (2 : Fin 5) 3, (Polynomial.X : Polynomial K)^closedVTranslatedTwoSlotExp x) =
      Polynomial.X^0
    have h : slotBand (2 : Fin 5) 3 = ({2} : Finset (Fin 4)) := by decide
    rw [h, Finset.prod_singleton]; rfl
  · change (∏ x ∈ slotBand (2 : Fin 5) 4, (Polynomial.X : Polynomial K)^closedVTranslatedTwoSlotExp x) =
      Polynomial.X^1
    have h : slotBand (2 : Fin 5) 4 = ({2,3} : Finset (Fin 4)) := by decide
    rw [h, Finset.prod_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.prod_singleton]
    change (Polynomial.X : Polynomial K)^0 * Polynomial.X^1 = Polynomial.X^1
    rw [pow_zero, one_mul]

theorem closedVTranslatedTwo_sixthDen :
    closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (sixthPivotDenominator K 2)) =
      (Polynomial.X : Polynomial K)^6 := by
  rw [closedVSwitchDen_sixth, map_pow, closedVTranslatedTwo_axis_v]

#print axioms closedVTranslatedTwo_VDen_table
#print axioms closedVTranslatedTwo_sixthDen
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
