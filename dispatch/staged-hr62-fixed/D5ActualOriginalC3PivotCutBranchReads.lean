import D5ActualOriginalC3PivotCutEquationRead

/-! Which literal component the middle q₂ = 2 cut meets. The maps
are the old marked left and right chain pieces and the fifth true
branch, not independent copies of a line. The cut reads X-2 on
C₃, minus two on C₂, and minus one on the first-ratio component. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance originalC3ReadMiddleRing : CommRing (ClosedVField K c i hi 2) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K (2 : Fin 5)) i hi (residue c)

theorem originalMiddleCut_read_C3 :
    closedVActualLeftBranch K c i hi (2 : Fin 4)
        (closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)) =
      Polynomial.X - Polynomial.C (2 : K) := by
  change closedVActualBranchRead K c i hi 2 (closedVAxisRead K false 0)
      (closedVLeftAxis_kills K (2 : Fin 4))
      (closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)) = _
  rw [closedVActualBranchRead_poly]
  change closedVAxisRead K false 0 (MvPolynomial.X (!false) - MvPolynomial.C (2 : K)) = _
  rw [map_sub, closedVAxisRead_other, closedVAxisRead_C]

theorem originalMiddleCut_read_C2 :
    closedVActualRightBranch K c i hi (1 : Fin 4)
        (closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)) =
      Polynomial.C (-(2 : K)) := by
  change closedVActualBranchRead K c i hi 2 (closedVAxisRead K true 0)
      (closedVRightAxis_kills K (1 : Fin 4))
      (closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)) = _
  rw [closedVActualBranchRead_poly]
  change closedVAxisRead K true 0 (MvPolynomial.X true - MvPolynomial.C (2 : K)) = _
  rw [map_sub, closedVAxisRead_selected, closedVAxisRead_C, ← map_sub, zero_sub]

theorem originalMiddleCut_read_C5 :
    closedVActualTranslatedTwo K c i hi
        (closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)) =
      Polynomial.C (-1 : K) := by
  change closedVActualBranchRead K c i hi 2 (closedVAxisRead K true 1)
      (closedVTranslatedTwo_kills K)
      (closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2)) = _
  rw [closedVActualBranchRead_poly]
  change closedVAxisRead K true 1 (MvPolynomial.X true - MvPolynomial.C (2 : K)) = _
  rw [map_sub, closedVAxisRead_selected, closedVAxisRead_C, ← map_sub]
  exact congrArg (Polynomial.C : K →+* Polynomial K) (by ring : (1 : K) - 2 = -1)

#print axioms originalMiddleCut_read_C3
#print axioms originalMiddleCut_read_C2
#print axioms originalMiddleCut_read_C5
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
