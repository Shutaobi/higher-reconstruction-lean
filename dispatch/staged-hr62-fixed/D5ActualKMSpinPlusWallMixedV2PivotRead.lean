import D5ActualKMSpinPlusWallMixedOldVY
import HROriginalKMSecondPivotCommon
import Mathlib.Tactic.Ring

/-! Use the checked original V₂ overlap arrow, with no replacement
of its double localization by a field-point argument. Its Cartan
part and normalized Y′ have the same old native readings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def actualKMSpinPlusWallMixedV2OriginalRing : EAt K 2 →+* OldVDenseU K :=
  (sixthPivotToOldCommonEquiv K 2).toRingHom.comp (sixthPivotDoubleRead K 2)

def actualKMSpinPlusWallMixedV2PivotRead : EAt K 2 →+* ActualKMSpinPlusWallUMixed K :=
  (actualKMSpinPlusWallMixedOldVRead K).comp (actualKMSpinPlusWallMixedV2OriginalRing K)

theorem actualKMSpinPlusWallMixedV2PivotRead_coeff (a : W4Universal.Cartan K) :
    actualKMSpinPlusWallMixedV2PivotRead K (eAtCoeff K 2 a) =
      actualKMSpinPlusWallVLineToMixed K (actualKMSpinPlusWallCoeff K a) := by
  let e := exactReciprocalSixthCommonEquiv K
  have h0 : e.symm (actualKMSpinPlusWallMixedV2OriginalRing K (eAtCoeff K 2 a)) =
      universalOldVCartanToSixth K a := sixthPivotToSixthCommonEquiv_marked K 2 a
  have h1 : e.symm (exactOldVDenseUCartan K a) = universalOldVCartanToSixth K a :=
    exactReciprocalSixthCommonEquiv_inv_cartan K a
  exact (congrArg (fun z : OldVDenseU K => actualKMSpinPlusWallMixedOldVRead K z)
    (e.symm.injective (h0.trans h1.symm))).trans (actualKMSpinPlusWallMixedOldVRead_cartan K a)

private theorem actualKMSpinPlusWallMixedV2_oldY_dense :
    residualDenseSigma K 2 (oldYAt K 2) = gY K := by
  rw [oldYAt, map_mul, residualDenseSigma_Q, residualDenseSigma_C, oldDenseQAt]
  calc
    _ = gY K * (gCoeff K (suffixAt K 2) * oldInvSuffix K 2) := by ring
    _ = _ := by rw [oldSuffixMulInv, mul_one]

theorem actualKMSpinPlusWallMixedV2OriginalRing_Y :
    actualKMSpinPlusWallMixedV2OriginalRing K (oldYAt K 2) = exactOldVDenseU_Y K := by
  change sixthPivotToOldCommonEquiv K 2
    (sixthPivotFromDenseRead K 2 (residualOpen K 2 (oldYAt K 2))) = _
  rw [sixthPivotToOldCommonEquiv_read]
  change exactOldVDenseURead K (residualDenseToOld K 2 (residualOpen K 2 (oldYAt K 2))) = exactOldVDenseURead K (gY K)
  rw [residualDenseToOld_read, actualKMSpinPlusWallMixedV2_oldY_dense]

theorem actualKMSpinPlusWallMixedV2PivotRead_Y :
    actualKMSpinPlusWallMixedV2PivotRead K (oldYAt K 2) =
      actualKMSpinPlusWallMixedOldVRead K (exactOldVDenseU_Y K) :=
  congrArg (fun z : OldVDenseU K => actualKMSpinPlusWallMixedOldVRead K z)
    (actualKMSpinPlusWallMixedV2OriginalRing_Y K)

#print axioms actualKMSpinPlusWallMixedV2PivotRead_coeff
#print axioms actualKMSpinPlusWallMixedV2OriginalRing_Y
#print axioms actualKMSpinPlusWallMixedV2PivotRead_Y
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
