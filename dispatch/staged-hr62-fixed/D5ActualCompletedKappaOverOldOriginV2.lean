import D5ActualOriginalWireZeroClosedOrigin
import HROriginalKMPublishedCompletedNamedFibreCover

/-! The observed completed κ fibre is also the Cartesian old Wire
fibre over the fixed polynomial origin. This pastes the checked
complete/arc squares and evaluates their same scalar maps. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HROriginalKMOriginalWireArcEquation HROriginalKMSixCompletedCartesian HROriginalKMPrincipalRingScheme
open HROriginalKMClosedWireOrigin HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

abbrev actualCompletedKappaToIndependentOld :
    publishedCompletedFieldFibre K c i hi (residue c) ⟶ independentOldRawScheme K :=
  publishedCompletedFieldFibre_toGraph K c i hi (residue c) ≫
    publishedIndependentCompletedToArc K c i hi ≫ publishedIndependentArcToOld K c i hi

def independentOldZeroClosedOriginPoint :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (OriginalWireZeroCartanRing K)) :=
  exactSpecMap (originalWireZeroOriginRead K)

theorem actualCompletedKappa_wire_base_reads :
    exactSpecMap (residue c) ≫ originalSixCompletedAdicMap K c ≫ exactSpecMap (wireToAffineArc c i hi) =
      exactSpecMap (originalWireClosedScalar K c i hi) := by
  simp only [originalSixCompletedAdicMap, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, originalWireClosedScalar, wireToActualCompletedTarget]

theorem actualCompletedKappa_origin_base_reads :
    independentOldZeroClosedOriginPoint K ≫ exactSpecMap (originalWireZeroCartanQuotient K) =
      exactSpecMap (originalWireClosedScalar K c i hi) := by
  simp only [independentOldZeroClosedOriginPoint, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  rw [originalWireZeroOriginRead_same_completed_residue K c i hi]

theorem actualCompletedKappa_overWire_through_oldOrigin :
    IsPullback (actualCompletedKappaToIndependentOld K c i hi) (publishedCompletedFieldFibre_toField K c i hi (residue c))
      (independentOldRawWireProjection K)
      (independentOldZeroClosedOriginPoint K ≫ exactSpecMap (originalWireZeroCartanQuotient K)) := by
  rw [actualCompletedKappa_origin_base_reads K c i hi, ← actualCompletedKappa_wire_base_reads K c i hi]
  exact (publishedCompletedFieldFibre_isPullback K c i hi (residue c)).paste_horiz
    (publishedIndependentCompleted_overWire_isPullback K c i hi)

#print axioms actualCompletedKappa_wire_base_reads
#print axioms actualCompletedKappa_origin_base_reads
#print axioms actualCompletedKappa_overWire_through_oldOrigin
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
