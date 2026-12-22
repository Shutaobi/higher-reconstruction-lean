import HROriginalKMClosedVPairDenominators
import HROriginalKMClosedVAxisPolynomial

/-! Actual overlap denominator visibility on the two reduced
chain axes, in both orders.  A non-neighbouring chart cannot
introduce an additional copy of an exceptional component. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

theorem closedVSwitchDen_farRight (r s : Fin 5) (h : s.val+1 < r.val) :
    closedVv K ∣ closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s)) := by
  let j : Fin 4 := ⟨r.val-2, by have hr := r.isLt; omega⟩
  have hj₁ : j.castSucc < r := by change r.val-2 < r.val; omega
  have hj₂ : ¬ j.castSucc < s := by change ¬ r.val-2 < s.val; omega
  have hj : j ∈ slotBand r s :=
    (slotBand_iff r s j).mpr (Or.inl ⟨hj₁,hj₂⟩)
  rw [closedVSwitchDen_specialize]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ hj)
  rw [closedVPivotSpecialize_projective, if_pos hj₁]
  have he : r.val - (j.val + 1) = 1 := by change r.val-(r.val-2+1)=1; omega
  rw [he, pow_one, mul_comm]
  exact dvd_mul_right _ _

theorem closedVAxis_v_zero (j : Bool) : closedVAxisRead K j 0 (closedVv K) = 0 := by
  cases j
  · change closedVAxisRead K false 0 (MvPolynomial.X false * MvPolynomial.X true) = 0
    rw [map_mul, closedVAxisRead_selected, map_zero, zero_mul]
  · change closedVAxisRead K true 0 (MvPolynomial.X false * MvPolynomial.X true) = 0
    rw [map_mul, closedVAxisRead_selected, map_zero, mul_zero]

theorem closedVAxis_farDen_zero (r s : Fin 5) (j : Bool) (h : r.val+1<s.val ∨ s.val+1<r.val) :
    closedVAxisRead K j 0 (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) = 0 := by
  have hv : closedVv K ∣ closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s)) :=
    h.elim (closedVSwitchDen_farLeft K r s) (closedVSwitchDen_farRight K r s)
  obtain ⟨z,hz⟩ := hv
  rw [hz, map_mul, closedVAxis_v_zero, zero_mul]

theorem closedVAxis_sixthDen_zero (r : Fin 5) (j : Bool) :
    closedVAxisRead K j 0 (closedVPivotSpecialize K r (sixthPivotDenominator K r)) = 0 := by
  rw [closedVSwitchDen_sixth, map_pow, closedVAxis_v_zero, zero_pow (by decide : 6 ≠ 0)]

theorem closedVAxis_left_forwardDen (j : Fin 4) :
    closedVAxisRead K false 0
      (closedVPivotSpecialize K j.castSucc (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ))) =
    Polynomial.X := by
  rw [closedVSwitchDen_adjacentLeft]
  exact closedVAxisRead_other K false 0

theorem closedVAxis_right_backwardDen (j : Fin 4) :
    closedVAxisRead K true 0
      (closedVPivotSpecialize K j.succ (pivotSwitchDenominator K j.succ (slotBand j.succ j.castSucc))) =
    Polynomial.X := by
  rw [closedVSwitchDen_adjacentRight]
  exact closedVAxisRead_other K true 0

theorem closedVAxis_left_backwardDen_zero (j : Fin 4) :
    closedVAxisRead K false 0
      (closedVPivotSpecialize K j.succ (pivotSwitchDenominator K j.succ (slotBand j.succ j.castSucc))) = 0 := by
  rw [closedVSwitchDen_adjacentRight]
  change closedVAxisRead K false 0 (MvPolynomial.X false) = _
  rw [closedVAxisRead_selected, map_zero]

theorem closedVAxis_right_forwardDen_zero (j : Fin 4) :
    closedVAxisRead K true 0
      (closedVPivotSpecialize K j.castSucc (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ))) = 0 := by
  rw [closedVSwitchDen_adjacentLeft]
  change closedVAxisRead K true 0 (MvPolynomial.X true) = _
  rw [closedVAxisRead_selected, map_zero]

#print axioms closedVSwitchDen_farRight
#print axioms closedVAxis_farDen_zero
#print axioms closedVAxis_sixthDen_zero
#print axioms closedVAxis_left_forwardDen
#print axioms closedVAxis_right_backwardDen
#print axioms closedVAxis_left_backwardDen_zero
#print axioms closedVAxis_right_forwardDen_zero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
