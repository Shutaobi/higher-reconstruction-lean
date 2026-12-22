import D5ActualKMChainSimpleWallOriginalRatio
import D5ActualKMOriginalAdjacentPairDenominator

/-! The genuine original adjacent overlap pulls back to the Laurent
chart on the simple-wall line, using its actual switched denominator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual OriginalRatioAmbient
open OriginalRatioAmbient.HROriginalSecondPivotBands HROriginalKMOriginalAdjacentVPair
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev ActualKMChainSimpleWallLaurent (j : Fin 4) :=
  Localization.Away (Polynomial.X : Polynomial (ActualKMChainSimpleWallBase K j))

def actualKMChainSimpleWallLeftToLaurent (j : Fin 4) :
    EAt K j.castSucc →+* ActualKMChainSimpleWallLaurent K j :=
  (algebraMap _ _).comp (actualKMChainSimpleWallPivotRead K j false)

omit [CharZero K] in
private theorem actualKMChainSimpleWallDenominator_unit (j : Fin 4) :
    IsUnit (actualKMChainSimpleWallLeftToLaurent K j (pivotSwitchDenominator K j.castSucc
      (slotBand j.castSucc j.succ))) := by
  rw [originalAdjacentVPair_denominator_ratio]
  change IsUnit (algebraMap (Polynomial (ActualKMChainSimpleWallBase K j))
    (ActualKMChainSimpleWallLaurent K j)
    (actualKMChainSimpleWallPivotRead K j false (projectiveValueAt K j.castSucc j)))
  rw [actualKMChainSimpleWall_left_ratio]
  exact IsLocalization.Away.algebraMap_isUnit (S := ActualKMChainSimpleWallLaurent K j) Polynomial.X

def actualKMChainSimpleWallPairRead (j : Fin 4) : OriginalAdjacentVPair K j →+* ActualKMChainSimpleWallLaurent K j :=
  IsLocalization.Away.lift (S := OriginalAdjacentVPair K j) (g := actualKMChainSimpleWallLeftToLaurent K j)
    (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ)) (actualKMChainSimpleWallDenominator_unit K j)

omit [CharZero K] in
theorem actualKMChainSimpleWallPairRead_left (j : Fin 4) (z : EAt K j.castSucc) :
    actualKMChainSimpleWallPairRead K j (originalAdjacentVPairLeft K j z) =
      actualKMChainSimpleWallLeftToLaurent K j z :=
  IsLocalization.Away.lift_eq (S := OriginalAdjacentVPair K j) (g := actualKMChainSimpleWallLeftToLaurent K j)
    (pivotSwitchDenominator K j.castSucc (slotBand j.castSucc j.succ)) (actualKMChainSimpleWallDenominator_unit K j) z

#print axioms actualKMChainSimpleWallPairRead
#print axioms actualKMChainSimpleWallPairRead_left
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
