import D5ActualNativeWallOriginLift
import D5ActualKMSpinPlusWallOriginUSixthWire
import HROriginalKMSixChartSurfaceRingDiagram

/-! The actual old U sixth limb of the fifth wall at the Cartan origin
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

def actualKMSpinPlusWallOriginUIntoOriginal :
    Spec (CommRingCat.of (Polynomial K)) ⟶ literalSixChartScheme K :=
  exactSpecMap (actualKMSpinPlusWallOriginUSixthRead K) ≫ literalSixChartIncl K none

theorem actualKMSpinPlusWallOriginUIntoOriginal_overWire :
    actualKMSpinPlusWallOriginUIntoOriginal K ≫ originalSixWireProjection K =
      exactSpecMap (Polynomial.C : K →+* Polynomial K) ≫ exactSpecMap (originalWireClosedScalar K c i hi) := by
  have hw : literalSixChartIncl K none ≫ originalSixWireProjection K =
      exactSpecMap (originalSixthSurfaceScalar K) :=
    (originalSixChartRing_actual_projection K none).symm
  rw [actualKMSpinPlusWallOriginUIntoOriginal,Category.assoc,hw]
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [actualKMSpinPlusWallOriginUSixthWire K c i hi]

def actualKMSpinPlusWallOriginUIntoClosedFibre :
    Spec (CommRingCat.of (Polynomial K)) ⟶ publishedCompletedFieldFibre K c i hi (residue c) :=
  actualNativeWallOriginLift K c i hi (actualKMSpinPlusWallOriginUIntoOriginal K)
    (exactSpecMap (Polynomial.C : K →+* Polynomial K)) (actualKMSpinPlusWallOriginUIntoOriginal_overWire K c i hi)

theorem actualKMSpinPlusWallOriginUIntoClosedFibre_reads_old :
    actualKMSpinPlusWallOriginUIntoClosedFibre K c i hi ≫ actualCompletedKappaToIndependentOld K c i hi =
      actualKMSpinPlusWallOriginUIntoOriginal K ≫ (nativeToIndependentOldRawIso K).hom :=
  actualNativeWallOriginLift_reads_old K c i hi _ _ _

theorem actualKMSpinPlusWallOriginUIntoClosedFibre_reads_base :
    actualKMSpinPlusWallOriginUIntoClosedFibre K c i hi ≫ publishedCompletedFieldFibre_toField K c i hi (residue c) =
      exactSpecMap (Polynomial.C : K →+* Polynomial K) :=
  actualNativeWallOriginLift_reads_field K c i hi _ _ _

#print axioms actualKMSpinPlusWallOriginUIntoOriginal_overWire
#print axioms actualKMSpinPlusWallOriginUIntoClosedFibre_reads_old
#print axioms actualKMSpinPlusWallOriginUIntoClosedFibre_reads_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
