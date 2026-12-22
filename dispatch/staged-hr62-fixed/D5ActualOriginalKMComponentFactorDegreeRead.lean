import D5ActualOriginalKMComponentFactorProjection
import D5ActualOriginalKMNormalizedDegreeMatrix

/-! The polynomial degree calculations now apply to the very same
actual projective factor maps on the five geometric components.
This is an affine-coordinate read, before the named Proj O(1) law. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open HROriginalPublishedCompletedAmbient HROriginalRawFiveGenerators
open HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualClosedVPivotFactorCoordinate_first (r : Fin 5) :
    actualClosedVPivotFactorCoordinate K c i hi r none = actualOriginalClosedFirstV K c i hi r :=
  congrArg (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c))
    (actualCanonicalVRawPivotRead_first K r)

theorem actualClosedVPivotFactorCoordinate_residual (r : Fin 5) (j : Fin 4) :
    actualClosedVPivotFactorCoordinate K c i hi r (some j) = actualOriginalClosedProjectiveRatio K c i hi r j :=
  congrArg (originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c))
    (actualCanonicalVRawPivotRead_residual K r j)

theorem actualKMComponentFactorPolynomial_degree (j a : Option (Fin 4)) :
    (actualKMComponentFactorPolynomial K c i hi j a).natDegree = actualKMExpectedRawFactorDegree j a := by
  rw [← actualKMRawFactorPolynomialDegree_reads K c i hi j a]
  cases j <;> cases a <;>
    simp only [actualKMComponentFactorPolynomial, actualKMRawFactorPolynomialDegree,
      actualClosedVPivotFactorCoordinate_first, actualClosedVPivotFactorCoordinate_residual]

#print axioms actualClosedVPivotFactorCoordinate_first
#print axioms actualClosedVPivotFactorCoordinate_residual
#print axioms actualKMComponentFactorPolynomial_degree
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
