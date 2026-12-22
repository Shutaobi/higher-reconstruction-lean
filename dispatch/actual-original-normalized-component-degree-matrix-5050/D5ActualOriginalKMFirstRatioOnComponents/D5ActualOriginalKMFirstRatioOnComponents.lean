import D5ActualOriginalKMFifthComponentSlots
import HROriginalKMClosedVSpecialization

/-! Read the literal first V-ratio coefficient (the none tag in
the original native pivot coefficient ring) on each actual closed
component. It vanishes identically on the four residual chain
components and is the line coordinate of the actual fifth. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface HROriginalKMClosedVPolynomial
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualOriginalFirstRatioFieldRing (r : Fin 5) :
    CommRing (originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def actualOriginalClosedFirstV (r : Fin 5) : ClosedVField K c i hi r :=
  originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
    (eAtCoeff K r (MvPolynomial.X none))

theorem actualOriginalClosedFirstV_reads (r : Fin 5) :
    actualOriginalClosedFirstV K c i hi r =
      closedVActualPolynomialRead K c i hi r (closedVp K * closedVq K) := by
  let f : ClosedVField K c i hi r ≃ ClosedVHypersurface K r :=
    (closedVActualFibreEquiv K c i hi r).toEquiv
  have h := (closedVActualFibreEquiv_read K c i hi r (eAtCoeff K r (MvPolynomial.X none))).trans
    (closedVActualPolynomialRead_equiv K c i hi r (closedVPivotSpecialize K r (eAtCoeff K r (MvPolynomial.X none)))).symm
  apply f.injective
  rw [closedVPivotSpecialize_v] at h
  exact h

theorem actualOriginalClosedFirstV_chain (a : Fin 4) :
    closedVActualLeftBranch K c i hi a (actualOriginalClosedFirstV K c i hi a.castSucc) = 0 ∧
    closedVActualRightBranch K c i hi a (actualOriginalClosedFirstV K c i hi a.succ) = 0 := by
  have hl : closedVAxisRead K false 0 (closedVp K) = 0 := by
    simpa only [closedVp, map_zero] using (closedVAxisRead_selected K false (0 : K))
  have hr : closedVAxisRead K true 0 (closedVq K) = 0 := by
    simpa only [closedVq, map_zero] using (closedVAxisRead_selected K true (0 : K))
  constructor
  · rw [actualOriginalClosedFirstV_reads, closedVActualLeftBranch, closedVActualBranchRead_poly,
      map_mul, hl, zero_mul]
  · rw [actualOriginalClosedFirstV_reads, closedVActualRightBranch, closedVActualBranchRead_poly,
      map_mul, hr, mul_zero]

theorem actualOriginalClosedFirstV_fifth :
    closedVActualTranslatedTwo K c i hi (actualOriginalClosedFirstV K c i hi 2) = Polynomial.X ∧
    closedVActualTranslatedThree K c i hi (actualOriginalClosedFirstV K c i hi 3) = Polynomial.X := by
  have hp : closedVAxisRead K true 1 (closedVp K) = Polynomial.X := closedVAxisRead_other K true 1
  have hq : closedVAxisRead K true 1 (closedVq K) = 1 := by
    simpa only [closedVq, map_one] using (closedVAxisRead_selected K true (1 : K))
  have hp' : closedVAxisRead K false 1 (closedVp K) = 1 := by
    simpa only [closedVp, map_one] using (closedVAxisRead_selected K false (1 : K))
  have hq' : closedVAxisRead K false 1 (closedVq K) = Polynomial.X := closedVAxisRead_other K false 1
  constructor
  · rw [actualOriginalClosedFirstV_reads, closedVActualTranslatedTwo, closedVActualBranchRead_poly,
      map_mul, hp, hq, mul_one]
  · rw [actualOriginalClosedFirstV_reads, closedVActualTranslatedThree, closedVActualBranchRead_poly,
      map_mul, hp', hq', one_mul]

#print axioms actualOriginalClosedFirstV_reads
#print axioms actualOriginalClosedFirstV_chain
#print axioms actualOriginalClosedFirstV_fifth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
