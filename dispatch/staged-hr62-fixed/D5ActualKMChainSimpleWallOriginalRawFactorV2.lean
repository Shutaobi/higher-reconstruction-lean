import D5ActualOriginalCanonicalVRawFactor
import HROriginalKMOriginalRawGraphOverPolynomial
import D5ActualKMChainSimpleWallWirePointRead

/-! The jth original marked ambient factor of the actual independent
resolution, observed on the very same native six model. Its scalar
projection is the original Wire quotient and no chosen frame is lost. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalRawAmbientFiveFactor HROriginalRawFiveGenerators HROriginalKMIndependentOldRawAtlas
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (j : Fin 4)

def actualKMChainSimpleWallRawFactor :
    literalSixChartScheme K ⟶ markedP1 (HROriginalWireBase.Raw K) :=
  originalRawGraphToGluedAmbient K ≫ rawAmbientToLine K (some j)

theorem actualKMChainSimpleWallRawFactor_over_wire :
    actualKMChainSimpleWallRawFactor K j ≫ lineToBase (HROriginalWireBase.Raw K) =
      originalSixWireProjection K ≫ originalWireSurfaceToPolynomial K := by
  calc
    _ = originalRawGraphToGluedAmbient K ≫ originalRawAmbientToPolynomial K := by
      rw [actualKMChainSimpleWallRawFactor, Category.assoc, rawAmbientToLine_over_polynomial]
    _ = _ := originalRawGraph_over_polynomial K

theorem actualKMChainSimpleWallRawFactor_pivot (r : Fin 5) :
    literalSixChartIncl K (some r) ≫ actualKMChainSimpleWallRawFactor K j =
      lineTestChart (actualCanonicalVRawPivotCoefficients K r) (actualCanonicalVRawPivotSlot K r (some j)) ≫
        lineInclude (HROriginalWireBase.Raw K) (actualCanonicalVRawPivotMark r (some j)) := by
  have h := actualCanonicalVRawPivot_originalLine K r (some j)
  change (literalSixChartIncl K (some r) ≫ (nativeToIndependentOldRawIso K).hom) ≫
      independentOldRawInAmbient K ≫ rawAmbientToLine K (some j) = _ at h
  calc
    _ = literalSixChartIncl K (some r) ≫
        ((nativeToIndependentOldRawIso K).hom ≫ independentOldRawInAmbient K) ≫ rawAmbientToLine K (some j) :=
      congrArg (fun f => literalSixChartIncl K (some r) ≫ f ≫ rawAmbientToLine K (some j))
        (nativeToIndependentOldRawIso_ambient K).symm
    _ = _ := by simpa only [Category.assoc] using h

omit [CharZero K] in
def actualKMChainSimpleWallRawPointRead :
    HROriginalWireBase.Raw K →+* ActualKMChainSimpleWallBase K j :=
  (actualKMChainSimpleWallWirePointRead K j).comp (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

#print axioms actualKMChainSimpleWallRawFactor_over_wire
#print axioms actualKMChainSimpleWallRawFactor_pivot
#print axioms actualKMChainSimpleWallRawPointRead
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
