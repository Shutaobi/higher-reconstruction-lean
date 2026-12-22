import D5ActualKMSpinPlusWallStandardContraction
import D5ActualOrdinaryReciprocalLineMarkedBase

/-! The full actual fifth simple-wall line on the existing marked
P¹, through the very same original U and V₂ geometry and contraction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMNamedSixFaithfulTarget HROriginalSecondSixthGlue
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallMarkedLineToOriginal :
    markedP1 (ActualKMSpinPlusWallBase K) ⟶ literalSixChartScheme K :=
  (nativeOrdinaryMarkedProjectiveIso (ActualKMSpinPlusWallBase K)).inv ≫ actualKMSpinPlusWallStandardToOriginal K

theorem actualKMSpinPlusWallMarkedLineToOriginal_left :
    (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫ nativeOrdinaryMarkedLeft (ActualKMSpinPlusWallBase K)) ≫
      actualKMSpinPlusWallMarkedLineToOriginal K = actualKMSpinPlusWallUHalfToOriginal K := by
  have h : actualKMSpinPlusWallStandardLeft K ≫ (nativeOrdinaryMarkedProjectiveIso (ActualKMSpinPlusWallBase K)).hom =
      exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫ nativeOrdinaryMarkedLeft (ActualKMSpinPlusWallBase K) := by
    rw [actualKMSpinPlusWallStandardLeft, Category.assoc, nativeOrdinaryMarkedProjectiveIso_read]
  rw [← h, Category.assoc, actualKMSpinPlusWallMarkedLineToOriginal, Iso.hom_inv_id_assoc,
    actualKMSpinPlusWallStandardToOriginal_left]

theorem actualKMSpinPlusWallMarkedLineToOriginal_right :
    nativeOrdinaryMarkedRight (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallMarkedLineToOriginal K =
      actualKMSpinPlusWallVHalfToOriginal K := by
  have h : actualKMSpinPlusWallStandardRight K ≫ (nativeOrdinaryMarkedProjectiveIso (ActualKMSpinPlusWallBase K)).hom =
      nativeOrdinaryMarkedRight (ActualKMSpinPlusWallBase K) :=
    nativeOrdinaryMarkedProjectiveIso_read (ActualKMSpinPlusWallBase K) true
  rw [← h, Category.assoc, actualKMSpinPlusWallMarkedLineToOriginal, Iso.hom_inv_id_assoc,
    actualKMSpinPlusWallStandardToOriginal_right]

theorem actualKMSpinPlusWallMarkedLineToOriginal_wire :
    actualKMSpinPlusWallMarkedLineToOriginal K ≫ originalSixWireProjection K =
      lineToBase (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallPointToWire K := by
  rw [actualKMSpinPlusWallMarkedLineToOriginal, Category.assoc, actualKMSpinPlusWallStandardToOriginal_wire,
    ← nativeOrdinaryMarkedProjectiveIso_overBase]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

#print axioms actualKMSpinPlusWallMarkedLineToOriginal_left
#print axioms actualKMSpinPlusWallMarkedLineToOriginal_right
#print axioms actualKMSpinPlusWallMarkedLineToOriginal_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
