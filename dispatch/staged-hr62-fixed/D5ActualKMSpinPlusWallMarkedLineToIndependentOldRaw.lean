import D5ActualKMSpinPlusWallMarkedLineToOriginal
import D5ActualKMSpinPlusWallNativeHalvesToOriginal32

/-! The marked spin-plus line in the independently glued original
32-chart closure. The two actual native legs and the true Wire
contraction are preserved by the checked original comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMPrincipalRingScheme HROriginalKMIndependentOldRawAtlas HROriginalSecondSixthGlue
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallMarkedLineToIndependentOldRaw :
    markedP1 (ActualKMSpinPlusWallBase K) ⟶ independentOldRawScheme K :=
  actualKMSpinPlusWallMarkedLineToOriginal K ≫ (nativeToIndependentOldRawIso K).hom

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_left :
    (exactPrincipalSpec (actualKMSpinPlusWallUSixthDenom K) ≫
        nativeOrdinaryMarkedLeft (ActualKMSpinPlusWallBase K)) ≫
      actualKMSpinPlusWallMarkedLineToIndependentOldRaw K =
      actualKMSpinPlusWallUHalfToOriginal32 K := by
  calc
    _ = actualKMSpinPlusWallUHalfToOriginal K ≫ (nativeToIndependentOldRawIso K).hom := by
      rw [actualKMSpinPlusWallMarkedLineToIndependentOldRaw, ← Category.assoc,
        actualKMSpinPlusWallMarkedLineToOriginal_left]
    _ = _ := Category.assoc _ _ _

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_right :
    nativeOrdinaryMarkedRight (ActualKMSpinPlusWallBase K) ≫
      actualKMSpinPlusWallMarkedLineToIndependentOldRaw K =
      actualKMSpinPlusWallVHalfToOriginal32 K := by
  calc
    _ = actualKMSpinPlusWallVHalfToOriginal K ≫ (nativeToIndependentOldRawIso K).hom := by
      rw [actualKMSpinPlusWallMarkedLineToIndependentOldRaw, ← Category.assoc,
        actualKMSpinPlusWallMarkedLineToOriginal_right]
    _ = _ := Category.assoc _ _ _

theorem actualKMSpinPlusWallMarkedLineToIndependentOldRaw_wire :
    actualKMSpinPlusWallMarkedLineToIndependentOldRaw K ≫ independentOldRawWireProjection K =
      lineToBase (ActualKMSpinPlusWallBase K) ≫ actualKMSpinPlusWallPointToWire K := by
  rw [actualKMSpinPlusWallMarkedLineToIndependentOldRaw,Category.assoc,
    nativeToIndependentOldRawIso_over_wire,actualKMSpinPlusWallMarkedLineToOriginal_wire]

#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_left
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_right
#print axioms actualKMSpinPlusWallMarkedLineToIndependentOldRaw_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
