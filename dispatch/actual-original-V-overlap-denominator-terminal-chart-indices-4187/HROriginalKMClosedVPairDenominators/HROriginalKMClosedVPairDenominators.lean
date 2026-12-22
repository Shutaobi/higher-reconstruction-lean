import HROriginalKMClosedVProjectiveSlots
import HROriginalKMSixChartActualPrincipalRings

/-! The true original principal overlap denominators after the
five-root specialization. Adjacent V pivots invert q/p; a
non-adjacent overlap and any sixth mixed overlap invert the
same original v on the closed fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalSecondPivotBands
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

theorem closedVSwitchDen_specialize (r : Fin 5) (J : Finset (Fin 4)) :
    closedVPivotSpecialize K r (pivotSwitchDenominator K r J) =
      ∏ j ∈ J, closedVPivotSpecialize K r (projectiveValueAt K r j) := by
  rw [pivotSwitchDenominator, switchDenominator, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  change closedVPivotSpecialize K r (ambientResidualRead K r (MvPolynomial.X j)) = _
  rw [ambientResidualRead_X]

private theorem closedVAdjBand (j : Fin 4) : slotBand j.castSucc j.succ = {j} := by
  fin_cases j <;> decide

theorem closedVSwitchDen_adjacentLeft (j : Fin 4) :
    closedVPivotSpecialize K j.castSucc (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ)) =
      closedVq K := by
  rw [closedVSwitchDen_specialize, closedVAdjBand, Finset.prod_singleton, closedVPivotSpecialize_projective]
  rw [if_neg (lt_irrefl _)]
  change closedVq K * closedVv K ^ (j.val-j.val) = _
  rw [Nat.sub_self, pow_zero, mul_one]

theorem closedVSwitchDen_adjacentRight (j : Fin 4) :
    closedVPivotSpecialize K j.succ (pivotSwitchDenominator K j.succ (slotBand j.succ j.castSucc)) =
      closedVp K := by
  rw [closedVSwitchDen_specialize, slotBand_symm j.succ j.castSucc, closedVAdjBand,
    Finset.prod_singleton, closedVPivotSpecialize_projective]
  have h : j.castSucc < j.succ := by change j.val < j.val + 1; omega
  rw [if_pos h]
  change closedVp K * closedVv K ^ ((j.val+1)-(j.val+1)) = _
  rw [Nat.sub_self, pow_zero, mul_one]

theorem closedVSwitchDen_farLeft (r s : Fin 5) (h : r.val + 1 < s.val) :
    closedVv K ∣ closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s)) := by
  let j : Fin 4 := ⟨r.val+1, by have hs := s.isLt; omega⟩
  have hj : j ∈ slotBand r s := by
    apply (slotBand_iff r s j).mpr
    right
    constructor
    · change r.val + 1 < s.val
      exact h
    · change ¬ (r.val + 1 < r.val)
      omega
  rw [closedVSwitchDen_specialize]
  apply dvd_trans _ (Finset.dvd_prod_of_mem _ hj)
  rw [closedVPivotSpecialize_projective, if_neg (by change ¬ (r.val + 1 < r.val); omega)]
  have he : j.val - r.val = 1 := by change (r.val+1)-r.val = 1; omega
  rw [he, pow_one, mul_comm]
  exact dvd_mul_right _ _

theorem closedVSwitchDen_sixth (r : Fin 5) :
    closedVPivotSpecialize K r (sixthPivotDenominator K r) = closedVv K ^ 6 := by
  simp only [sixthPivotDenominator, sixthPivotNativeU, vProduct, headProduct, map_mul,
    closedVPivotSpecialize_ell, closedVPivotSpecialize_v]
  change closedVv K * closedVv K * closedVv K * closedVv K * closedVv K * closedVv K = _
  ring

#print axioms closedVSwitchDen_specialize
#print axioms closedVSwitchDen_adjacentLeft
#print axioms closedVSwitchDen_adjacentRight
#print axioms closedVSwitchDen_farLeft
#print axioms closedVSwitchDen_sixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
