import D5ActualOriginalC3PivotCutEquationRead

/-! Push the literal old q₂ − 2 cut through the actual closed-fibre
arrow, before taking any reduction or quotient by the cut. This
checks that the cut used for the intersection multiplicity is the
one defined by the genuine pre-arc pivot coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance originalC3OldCutFibreRing : CommRing (ClosedVField K c i hi 2) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K (2 : Fin 5)) i hi (residue c)

theorem originalC3OldPivotCut_from_actual_old :
    originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K (2 : Fin 5))
        i hi (residue c) (originalC3OldPivotCutMark K) =
      closedVActualPolynomialRead K c i hi 2 (closedVAxisMark K true 2) := by
  let e : ClosedVField K c i hi 2 ≃+* ClosedVHypersurface K 2 := closedVActualFibreEquiv K c i hi 2
  let b := originalC3OldPivotCutMark K
  let x := closedVAxisMark K true (2 : K)
  apply e.injective
  calc
    e (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K (2 : Fin 5))
        i hi (residue c) b) =
      closedVHypersurfaceRead K 2 (closedVPivotSpecialize K 2 b) :=
        closedVActualFibreEquiv_read K c i hi 2 b
    _ = closedVHypersurfaceRead K 2 x :=
      congrArg (closedVHypersurfaceRead K 2) (originalC3OldPivotCutMark_central K)
    _ = e (closedVActualPolynomialRead K c i hi 2 x) :=
      (closedVActualPolynomialRead_equiv K c i hi 2 x).symm

#print axioms originalC3OldPivotCut_from_actual_old
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
