import D5ActualOriginalOldRawClosedVertexScalar
import D5ActualCompletedKappaOverOldOrigin
import HROriginalKMMarkedP1StandardCartesian
import HROriginalKMIndependentOldRawWireOverPolynomial

/-! Define the marked factor from the old graph over the fixed
old polynomial vertex, using only its original Raw projection and
the genuine standard P1 pullback. This definition does not use a
completed projective factor. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalKMIndependentOldRawAtlas HROriginalRawAmbientFiveFactor HROriginalKMMarkedP1
open HROriginalSecondSixthGlue HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem actualOldFibre_originalFactor_square (j : P1Slot) :
    (actualCompletedKappaToIndependentOld K c i hi ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j) ≫
      lineToBase (HROriginalWireBase.Raw K) =
    publishedCompletedFieldFibre_toField K c i hi (residue c) ≫
      exactSpecMap (originalOldRawClosedVertexScalar K) := by
  simp only [Category.assoc, rawAmbientToLine_over_polynomial,
    ← independentOldRawWireProjection_over_polynomial]
  rw [← Category.assoc, (actualCompletedKappa_overWire_through_oldOrigin K c i hi).w]
  simp only [Category.assoc, independentOldZeroClosedOriginPoint, originalWireSurfaceToPolynomial,
    originalOldRawClosedVertexScalar, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    RingHom.comp_assoc]

def actualOldFibre_originalClosedFactor (j : P1Slot) :
    publishedCompletedFieldFibre K c i hi (residue c) ⟶ markedP1 K :=
  (lineStandardBaseChange_isPullback (originalOldRawClosedVertexScalar K)).lift
    (actualCompletedKappaToIndependentOld K c i hi ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j)
    (publishedCompletedFieldFibre_toField K c i hi (residue c))
    (actualOldFibre_originalFactor_square K c i hi j)

theorem actualOldFibre_originalClosedFactor_reads_raw (j : P1Slot) :
    actualOldFibre_originalClosedFactor K c i hi j ≫
      lineStandardBaseChangeMap (originalOldRawClosedVertexScalar K) =
    actualCompletedKappaToIndependentOld K c i hi ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j :=
  (lineStandardBaseChange_isPullback (originalOldRawClosedVertexScalar K)).lift_fst _ _ _

theorem actualOldFibre_originalClosedFactor_reads_ground (j : P1Slot) :
    actualOldFibre_originalClosedFactor K c i hi j ≫ lineToBase K =
      publishedCompletedFieldFibre_toField K c i hi (residue c) :=
  (lineStandardBaseChange_isPullback (originalOldRawClosedVertexScalar K)).lift_snd _ _ _

#print axioms actualOldFibre_originalFactor_square
#print axioms actualOldFibre_originalClosedFactor_reads_raw
#print axioms actualOldFibre_originalClosedFactor_reads_ground
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
end
