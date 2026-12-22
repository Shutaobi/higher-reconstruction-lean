import HROriginalKMClosedVReducedBranchDenominators

/-! Complete original chart-denominator table for either chain
axis. This includes the empty, reciprocal and identical chart
preimages; no chart intersection is inferred from a picture. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands
universe u
variable (K : Type u) [Field K]

theorem closedVAxisOriginalDen_table (r s : Fin 5) (j : Bool) :
    closedVAxisRead K j 0 (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) =
      if r=s then 1
      else if (if j then s.val+1=r.val else r.val+1=s.val) then Polynomial.X else 0 := by
  by_cases h : r=s
  · subst s
    rw [if_pos rfl, slotBand_self, closedVSwitchDen_specialize, Finset.prod_empty, map_one]
  · rw [if_neg h]
    by_cases ha : r.val+1=s.val
    · let k : Fin 4 := ⟨r.val, by have hs := s.isLt; omega⟩
      have hr : k.castSucc = r := Fin.ext rfl
      have hs : k.succ = s := Fin.ext ha
      have hn : ¬s.val+1=r.val := by omega
      cases j
      · change closedVAxisRead K false 0 (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) =
          (if r.val+1=s.val then Polynomial.X else 0)
        rw [if_pos ha, ← hr, ← hs]
        exact closedVAxis_left_forwardDen K k
      · change closedVAxisRead K true 0 (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) =
          (if s.val+1=r.val then Polynomial.X else 0)
        rw [if_neg hn, ← hr, ← hs]
        exact closedVAxis_right_forwardDen_zero K k
    · by_cases hb : s.val+1=r.val
      · let k : Fin 4 := ⟨s.val, by have hr := r.isLt; omega⟩
        have hs : k.castSucc = s := Fin.ext rfl
        have hr : k.succ = r := Fin.ext hb
        cases j
        · change closedVAxisRead K false 0 (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) =
            (if r.val+1=s.val then Polynomial.X else 0)
          rw [if_neg ha, ← hr, ← hs]
          exact closedVAxis_left_backwardDen_zero K k
        · change closedVAxisRead K true 0 (closedVPivotSpecialize K r (pivotSwitchDenominator K r (slotBand r s))) =
            (if s.val+1=r.val then Polynomial.X else 0)
          rw [if_pos hb, ← hr, ← hs]
          exact closedVAxis_right_backwardDen K k
      · have hf : r.val+1<s.val ∨ s.val+1<r.val := by
          have hv : r.val ≠ s.val := fun w => h (Fin.ext w)
          omega
        have hh : ¬(if j then s.val+1=r.val else r.val+1=s.val) := by cases j <;> assumption
        rw [if_neg hh]
        exact closedVAxis_farDen_zero K r s j hf

#print axioms closedVAxisOriginalDen_table
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
