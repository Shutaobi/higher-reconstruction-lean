import D5ActualIndependentOldChosenBundleScalars
import HROriginalKMIndependentOldRawTwoBaseChanges
import D5ActualBundleTransportIsoUnit
import D5ActualRelativeSectionUnitAlongComposite

/-! The two actual bundle section units on the two certified
cartesian maps to the independently glued original model. The
origin unit is canonical for the actual scheme isomorphism; the
two genuine pullback units on the arc and adic maps are retained
as inputs and are not constructed from their scheme diagrams alone. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixArcGlued HROriginalKMSixArcToOld
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedToArc
universe u
variable (K : Type u) [Field K] [CharZero K] (c : K)
variable (U : (independentOldRawScheme K).Modules) (T₁ : (originalSixArcGlued K c).Modules)
variable (η₁ : NativeActualRelativeSectionUnit (originalSixArcToOld K c) (nativeD5IndependentOldTransportedBundle K U) T₁)

def nativeD5IndependentOldArcSectionUnit :
    NativeActualRelativeSectionUnit (originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) U T₁ :=
  (nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U).alongComposite η₁

theorem nativeD5IndependentOldArcSectionUnit_reads
    (W : (independentOldRawScheme K).Opens) (x : chartSections W U) :
    (nativeD5IndependentOldArcSectionUnit K c U T₁ η₁).nat.app (op W) x =
      η₁.nat.app (op ((nativeToIndependentOldRawIso K).hom ⁻¹ᵁ W))
        ((nativeActualBundleTransportIsoUnit (nativeToIndependentOldRawIso K) U).nat.app (op W) x) := rfl

variable (i : K) (hi : i ^ 2 = -1) (T₂ : (originalSixCompletedGlued K c i hi).Modules)
variable (η₂ : NativeActualRelativeSectionUnit (originalSixCompletedToArc K c i hi) T₁ T₂)

def nativeD5IndependentOldCompletedSectionUnit :
    NativeActualRelativeSectionUnit
      (originalSixCompletedToArc K c i hi ≫ originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) U T₂ :=
  (nativeD5IndependentOldArcSectionUnit K c U T₁ η₁).alongComposite η₂

theorem nativeD5IndependentOldCompletedSectionUnit_reads
    (W : (independentOldRawScheme K).Opens) (x : chartSections W U) :
    (nativeD5IndependentOldCompletedSectionUnit K c U T₁ η₁ i hi T₂ η₂).nat.app (op W) x =
      η₂.nat.app (op ((originalSixArcToOld K c ≫ (nativeToIndependentOldRawIso K).hom) ⁻¹ᵁ W))
        ((nativeD5IndependentOldArcSectionUnit K c U T₁ η₁).nat.app (op W) x) := rfl

#print axioms nativeD5IndependentOldArcSectionUnit
#print axioms nativeD5IndependentOldArcSectionUnit_reads
#print axioms nativeD5IndependentOldCompletedSectionUnit
#print axioms nativeD5IndependentOldCompletedSectionUnit_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
