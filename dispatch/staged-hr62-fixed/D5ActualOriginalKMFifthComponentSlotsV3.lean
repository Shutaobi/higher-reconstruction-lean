import HROriginalKMClosedVProjectiveSlots
import HROriginalKMClosedVActualReducedBranchReads

/-! The fifth exceptional component reads all four of the same
Katz--Morrison projective slots on both actual charts. The slot 2
reciprocal is precisely 1, so the two original frames select the
same component, not the adjacent fourth component. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualKMRatioFieldRing (r : Fin 5) :
    CommRing (originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def actualOriginalClosedProjectiveRatio (r : Fin 5) (j : Fin 4) : ClosedVField K c i hi r :=
  originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
    (projectiveValueAt K r j)

theorem actualOriginalClosedProjectiveRatio_reads (r : Fin 5) (j : Fin 4) :
    actualOriginalClosedProjectiveRatio K c i hi r j =
      closedVActualPolynomialRead K c i hi r (closedVPivotSpecialize K r (projectiveValueAt K r j)) := by
  let F : ClosedVField K c i hi r ≃ ClosedVHypersurface K r :=
    (closedVActualFibreEquiv K c i hi r).toEquiv
  exact F.injective ((closedVActualFibreEquiv_read K c i hi r (projectiveValueAt K r j)).trans
    (closedVActualPolynomialRead_equiv K c i hi r
      (closedVPivotSpecialize K r (projectiveValueAt K r j))).symm)

variable {K}

def actualKMFifthSlotValue (j : Fin 4) : Polynomial K :=
  if j = 0 then Polynomial.X ^ 2 else
  if j = 1 then Polynomial.X else
  if j = 2 then 1 else Polynomial.X

omit [CharZero K] in
private theorem actualClosedFifthTwo_slots (j : Fin 4) :
    closedVAxisRead K true 1 (closedVPivotSpecialize K 2 (projectiveValueAt K 2 j)) = actualKMFifthSlotValue j := by
  have hp : closedVAxisRead K true 1 (closedVp K) = Polynomial.X :=
    closedVAxisRead_other K true 1
  have hq : closedVAxisRead K true 1 (closedVq K) = 1 := by
    simpa only [closedVq, map_one] using (closedVAxisRead_selected K true (1 : K))
  have hv : closedVAxisRead K true 1 (closedVv K) = Polynomial.X := by
    rw [closedVv, map_mul, hp, hq, mul_one]
  rw [closedVPivotSpecialize_projective]
  fin_cases j <;> simp (disch := decide) [actualKMFifthSlotValue, hp, hq, hv, pow_two]

omit [CharZero K] in
private theorem actualClosedFifthThree_slots (j : Fin 4) :
    closedVAxisRead K false 1 (closedVPivotSpecialize K 3 (projectiveValueAt K 3 j)) = actualKMFifthSlotValue j := by
  have hp : closedVAxisRead K false 1 (closedVp K) = 1 := by
    simpa only [closedVp, map_one] using (closedVAxisRead_selected K false (1 : K))
  have hq : closedVAxisRead K false 1 (closedVq K) = Polynomial.X :=
    closedVAxisRead_other K false 1
  have hv : closedVAxisRead K false 1 (closedVv K) = Polynomial.X := by
    rw [closedVv, map_mul, hp, hq, one_mul]
  rw [closedVPivotSpecialize_projective]
  fin_cases j <;> simp (disch := decide) [actualKMFifthSlotValue, hp, hq, hv, pow_two]

variable (K)

theorem actualOriginalFifthComponent_two_slots (j : Fin 4) :
    closedVActualTranslatedTwo K c i hi (actualOriginalClosedProjectiveRatio K c i hi 2 j) =
      actualKMFifthSlotValue j := by
  rw [actualOriginalClosedProjectiveRatio_reads, closedVActualTranslatedTwo, closedVActualBranchRead_poly]
  exact actualClosedFifthTwo_slots j

theorem actualOriginalFifthComponent_three_slots (j : Fin 4) :
    closedVActualTranslatedThree K c i hi (actualOriginalClosedProjectiveRatio K c i hi 3 j) =
      actualKMFifthSlotValue j := by
  rw [actualOriginalClosedProjectiveRatio_reads, closedVActualTranslatedThree, closedVActualBranchRead_poly]
  exact actualClosedFifthThree_slots j

#print axioms actualOriginalClosedProjectiveRatio_reads
#print axioms actualOriginalFifthComponent_two_slots
#print axioms actualOriginalFifthComponent_three_slots
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
