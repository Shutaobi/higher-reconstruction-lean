import D5ActualOriginalClosedFactorReadsOld
import D5ActualPublishedClosedFibreChartReadsOld
import D5ActualOriginalCanonicalVRawFactor
import D5ActualLineTestFactorAfterBaseChange

/-! On each actual V-chart of the completed closed fibre, the actual
global factor lands in the original marked affine chart of P1 and
reads its original marked slot, not an arbitrary polynomial. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme HROriginalRawAmbientFiveFactor
open HROriginalRawFiveGenerators HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedNamedFibre HROriginalPublishedCompletedOverPolynomial
open HROriginalSecondChartOriginalSurface HROriginalChartFieldFibre HROriginalKMCompletedAffineOverIndependentOld
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedVOriginalFactorRing (r : Fin 5) :
    CommRing (originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c)) :=
  originalChartFieldFibreCommRing c (originalPivotSurfaceScalar K r) i hi (residue c)

def actualClosedVPivotFactorCoordinate (r : Fin 5) (j : P1Slot) :
    originalChartFieldFibreRing c (originalPivotSurfaceScalar K r) i hi (residue c) :=
  originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
    (actualCanonicalVRawPivotSlot K r j)

theorem actualClosedVPivotFactor_affine_read (r : Fin 5) (j : P1Slot) :
    publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r) ≫ actualCompletedClosedFactor K c i hi j =
      lineTestChart (originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K r) i hi (residue c))
        (actualClosedVPivotFactorCoordinate K c i hi r j) ≫ lineInclude K (actualCanonicalVRawPivotMark r j) := by
  let a := publishedCompletedNamedFibreChartIncl K c i hi (residue c) (some r)
  let z := originalChartFieldFibre_oldWireRead c (originalPivotSurfaceScalar K r) i hi (residue c)
  let p := originalChartFieldFibre_scalar c (originalPivotSurfaceScalar K r) i hi (residue c)
  let x := actualClosedVPivotFactorCoordinate K c i hi r j
  refine actualLineTestFactor_recognize_twice (completedAmbientBaseRead K c i hi) (residue c)
    (z.comp (actualCanonicalVRawPivotCoefficients K r)) p x (actualCanonicalVRawPivotMark r j)
    (a ≫ actualCompletedClosedFactor K c i hi j) ?_ ?_
  · calc
      _ = (a ≫ publishedCompletedFieldFibre_toGraph K c i hi (residue c) ≫
        publishedIndependentCompletedForgetToOld K c i hi) ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j := by
        simp only [Category.assoc, actualCompletedClosedFactor_reads_original]
      _ = exactSpecMap z ≫ originalSixChartIntoIndependentOld K (some r) ≫
        independentOldRawInAmbient K ≫ rawAmbientToLine K j := by
        simpa only [Category.assoc] using
          congrArg (fun g => g ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j)
            (actualPublishedClosedFibreChart_reads_original K c i hi (some r))
      _ = _ := by
        simp only [actualCanonicalVRawPivot_originalLine, lineTestFactor_natural, x,
          actualClosedVPivotFactorCoordinate, z]
  · rw [Category.assoc, actualCompletedClosedFactor_reads_field]
    exact publishedCompletedNamedFibreChartIncl_reads_field K c i hi (residue c) (some r)

#print axioms actualClosedVPivotFactor_affine_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
end
