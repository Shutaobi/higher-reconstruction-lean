import D5ActualNativeWallOriginLift
import D5ActualKMSpinPlusWallOriginVPivotWire
import HROriginalKMSixChartSurfaceRingDiagram

/-! The actual old V₂ limb of the fifth wall at the Cartan origin
lifts to the completed κ fibre with both prescribed projections. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalSecondSixthGlue HROriginalKMNamedSixFaithfulTarget HROriginalKMIndependentOldRawAtlas
open HROriginalSecondChartOriginalSurface HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMClosedWireOrigin HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)

def actualKMSpinPlusWallOriginVIntoOriginal :
    Spec (CommRingCat.of (Polynomial K)) ⟶ literalSixChartScheme K :=
  exactSpecMap (actualKMSpinPlusWallOriginVPivotRead K) ≫ literalSixChartIncl K (some 2)

theorem actualKMSpinPlusWallOriginVIntoOriginal_overWire :
    actualKMSpinPlusWallOriginVIntoOriginal K ≫ originalSixWireProjection K =
      exactSpecMap (Polynomial.C : K →+* Polynomial K) ≫ exactSpecMap (originalWireClosedScalar K c i hi) := by
  have hw : literalSixChartIncl K (some 2) ≫ originalSixWireProjection K =
      exactSpecMap (originalPivotSurfaceScalar K 2) :=
    (originalSixChartRing_actual_projection K (some 2)).symm
  rw [actualKMSpinPlusWallOriginVIntoOriginal,Category.assoc,hw]
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [actualKMSpinPlusWallOriginVPivotWire K c i hi]

def actualKMSpinPlusWallOriginVIntoClosedFibre :
    Spec (CommRingCat.of (Polynomial K)) ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  actualNativeWallOriginLift K c i hi (actualKMSpinPlusWallOriginVIntoOriginal K)
    (exactSpecMap (Polynomial.C : K →+* Polynomial K)) (actualKMSpinPlusWallOriginVIntoOriginal_overWire K c i hi)

theorem actualKMSpinPlusWallOriginVIntoClosedFibre_reads_old :
    actualKMSpinPlusWallOriginVIntoClosedFibre K c i hi ≫ actualCompletedKappaToIndependentOld K c i hi =
      actualKMSpinPlusWallOriginVIntoOriginal K ≫ (nativeToIndependentOldRawIso K).hom :=
  actualNativeWallOriginLift_reads_old K c i hi _ _ _

theorem actualKMSpinPlusWallOriginVIntoClosedFibre_reads_base :
    actualKMSpinPlusWallOriginVIntoClosedFibre K c i hi ≫ publishedCompletedFieldFibre_toField K c i hi (residue c) =
      exactSpecMap (Polynomial.C : K →+* Polynomial K) :=
  actualNativeWallOriginLift_reads_field K c i hi _ _ _

#print axioms actualKMSpinPlusWallOriginVIntoOriginal_overWire
#print axioms actualKMSpinPlusWallOriginVIntoClosedFibre_reads_old
#print axioms actualKMSpinPlusWallOriginVIntoClosedFibre_reads_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
