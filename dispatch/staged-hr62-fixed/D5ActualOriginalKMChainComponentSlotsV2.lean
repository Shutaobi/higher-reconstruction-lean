import D5ActualOriginalKMFifthComponentSlots

/-! On each of the original first four exceptional components the
designated projective slot is the coordinate, and every other
dehomogenized slot is zero, in both inherited affine frames. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K]

private theorem actualClosedKMChainLeft_slots (a j : Fin 4) :
    closedVAxisRead K false 0 (closedVPivotSpecialize K a.castSucc (projectiveValueAt K a.castSucc j)) =
      if j = a then Polynomial.X else 0 := by
  have hp : closedVAxisRead K false 0 (closedVp K) = 0 := by
    simpa only [closedVp, map_zero] using (closedVAxisRead_selected K false (0 : K))
  have hq : closedVAxisRead K false 0 (closedVq K) = Polynomial.X :=
    closedVAxisRead_other K false 0
  have hv : closedVAxisRead K false 0 (closedVv K) = 0 := by
    rw [closedVv, map_mul, hp, zero_mul]
  rw [closedVPivotSpecialize_projective]
  by_cases hh : j.castSucc < a.castSucc
  · have hne : j ≠ a := by
      intro e
      subst j
      exact (lt_irrefl _) hh
    rw [if_pos hh, if_neg hne, map_mul, hp, zero_mul]
  · by_cases hja : j = a
    · subst j
      have hz : a.val - a.castSucc.val = 0 := Nat.sub_self _
      rw [if_neg hh, if_pos rfl, hz, pow_zero, mul_one, hq]
    · have hnot : ¬ j.val < a.val := hh
      have hvne : j.val ≠ a.val := fun e => hja (Fin.ext e)
      have hpow : j.val - a.castSucc.val ≠ 0 := by
        change j.val - a.val ≠ 0
        omega
      rw [if_neg hh, if_neg hja, map_mul, map_pow, hq, hv, zero_pow hpow, mul_zero]

private theorem actualClosedKMChainRight_slots (a j : Fin 4) :
    closedVAxisRead K true 0 (closedVPivotSpecialize K a.succ (projectiveValueAt K a.succ j)) =
      if j = a then Polynomial.X else 0 := by
  have hp : closedVAxisRead K true 0 (closedVp K) = Polynomial.X :=
    closedVAxisRead_other K true 0
  have hq : closedVAxisRead K true 0 (closedVq K) = 0 := by
    simpa only [closedVq, map_zero] using (closedVAxisRead_selected K true (0 : K))
  have hv : closedVAxisRead K true 0 (closedVv K) = 0 := by
    rw [closedVv, map_mul, hq, mul_zero]
  rw [closedVPivotSpecialize_projective]
  by_cases hh : j.castSucc < a.succ
  · by_cases hja : j = a
    · subst j
      have zero : a.succ.val - (a.val + 1) = 0 := Nat.sub_self _
      rw [if_pos hh, if_pos rfl, zero, pow_zero, mul_one, hp]
    · have hlt : j.val < a.val + 1 := hh
      have hvne : j.val ≠ a.val := fun e => hja (Fin.ext e)
      have hpow : a.succ.val - (j.val + 1) ≠ 0 := by
        change a.val + 1 - (j.val + 1) ≠ 0
        omega
      rw [if_pos hh, if_neg hja, map_mul, map_pow, hp, hv, zero_pow hpow, mul_zero]
  · have hne : j ≠ a := by
      intro e
      subst j
      exact hh (show a.val < a.val + 1 from Nat.lt_succ_self _)
    rw [if_neg hh, if_neg hne, map_mul, hq, zero_mul]

variable [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualOriginalKMChainComponent_left_slots (a j : Fin 4) :
    closedVActualLeftBranch K c i hi a (actualOriginalClosedProjectiveRatio K c i hi a.castSucc j) =
      if j = a then Polynomial.X else 0 := by
  rw [actualOriginalClosedProjectiveRatio_reads, closedVActualLeftBranch, closedVActualBranchRead_poly]
  exact actualClosedKMChainLeft_slots K a j

theorem actualOriginalKMChainComponent_right_slots (a j : Fin 4) :
    closedVActualRightBranch K c i hi a (actualOriginalClosedProjectiveRatio K c i hi a.succ j) =
      if j = a then Polynomial.X else 0 := by
  rw [actualOriginalClosedProjectiveRatio_reads, closedVActualRightBranch, closedVActualBranchRead_poly]
  exact actualClosedKMChainRight_slots K a j

#print axioms actualOriginalKMChainComponent_left_slots
#print axioms actualOriginalKMChainComponent_right_slots
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
