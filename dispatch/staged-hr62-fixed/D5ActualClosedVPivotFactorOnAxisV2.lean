import D5ActualClosedVPivotFactorAffineRead
import HROriginalKMClosedVActualReducedBranchReads
import HROriginalKMClosedFieldOrdinaryLineCompare

/-! A true old V-axis branch tests the actual global P1 projection
over exactly its own ground field. Both the original coordinate
and the coefficient K survive the actual closed-fibre base change. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalPublishedCompletedAmbient HROriginalPublishedNamedFibre HROriginalRawFiveGenerators
open HROriginalKMClosedVPolynomial HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme HROriginalRawAmbientFiveFactor
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedActualLineSourceRing (r : Fin 5) :
    CommRing (originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

theorem actualClosedVAxisBranch_scalar (r : Fin 5) (u : Bool) (b : K)
    (h : closedVAxisRead K u b (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0) (a : K) :
    closedVActualBranchRead K c i hi r (closedVAxisRead K u b) h
      (originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K r) i hi (residue c) a) =
        Polynomial.C a := by
  rw [← closedVActualPolynomialRead_C K c i hi r, closedVActualBranchRead_poly, closedVAxisRead_C]

theorem actualClosedVPivotFactor_on_axis (r : Fin 5) (u : Bool) (b : K)
    (h : closedVAxisRead K u b (closedVPrincipalEquation r (closedVp K) (closedVq K)) = 0)
    (j : P1Slot) :
    exactSpecMap ((closedOrdinaryPolynomialToLine K).comp
      (closedVActualBranchRead K c i hi r (closedVAxisRead K u b) h)) ≫
        publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) ≫
          actualCompletedClosedFactor K c i hi j =
      lineTestChart (MvPolynomial.C : K →+* LineAffineRing K)
        (closedOrdinaryPolynomialToLine K
          (closedVActualBranchRead K c i hi r (closedVAxisRead K u b) h
            (actualClosedVPivotFactorCoordinate K c i hi r j))) ≫
        lineInclude K (actualCanonicalVRawPivotMark r j) := by
  let q := closedVActualBranchRead K c i hi r (closedVAxisRead K u b) h
  let p := (closedOrdinaryPolynomialToLine K).comp q
  let k := originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K r) i hi (residue c)
  have hp : p.comp k = (MvPolynomial.C : K →+* LineAffineRing K) := by
    apply RingHom.ext
    intro a
    change closedOrdinaryPolynomialToLine K (q (k a)) = MvPolynomial.C a
    rw [actualClosedVAxisBranch_scalar K c i hi r u b h, closedOrdinaryPolynomialToLine_C]
  have hf := lineTestFactor_natural p k (actualClosedVPivotFactorCoordinate K c i hi r j)
    (actualCanonicalVRawPivotMark r j)
  rw [hp] at hf
  rw [actualClosedVPivotFactor_affine_read]
  exact hf

#print axioms actualClosedVAxisBranch_scalar
#print axioms actualClosedVPivotFactor_on_axis
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
