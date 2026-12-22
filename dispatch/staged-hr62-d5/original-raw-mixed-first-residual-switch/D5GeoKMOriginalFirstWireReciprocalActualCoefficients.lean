import D5GeoKMUniversalOriginalRawReciprocalCommonReads
import D5GeoKMUniversalFirstFullWireOverlapEquiv

/-! Independent dense coefficient readings on the original two wire
quotients, restricted to the actual first reciprocal. Both use the old
marked common function ring, and neither is defined by transporting
the other through an equivalence. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u
variable (K : Type u) [Field K]

private def reciprocalWireUBaseActualRead : FirstUProductCut K →+* OldVDenseU K :=
  ((exactSixthVToOldVDenseU K).comp (universalSixthChartRead K)).comp (firstUProductCutToChart K)

private def reciprocalWireVBaseActualRead : FirstVProductCut K →+* OldVDenseU K :=
  ((exactOldVDenseURead K).comp (oldVOpen K)).comp (firstVProductCutToChart K)

private theorem reciprocalWireUBaseActualRead_mk (a : FirstUProduct K) :
    reciprocalWireUBaseActualRead K (firstUProductCutRead K a) = firstOriginalUCommon K a :=
  congrArg ((exactSixthVToOldVDenseU K).comp (universalSixthChartRead K)) (firstUProductCutToChart_read K a)

private theorem reciprocalWireVBaseActualRead_mk (a : FirstUProduct K) :
    reciprocalWireVBaseActualRead K (firstVProductCutRead K a) = firstOriginalVCommon K a :=
  congrArg ((exactOldVDenseURead K).comp (oldVOpen K)) (firstVProductCutToChart_read K a)

private theorem reciprocalWireUMark_unit : IsUnit (reciprocalWireUBaseActualRead K (fullFirstURatio K)) := by
  rw [fullFirstURatio, reciprocalWireUBaseActualRead_mk]
  exact isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (firstOriginalCommon_UV K))

private theorem reciprocalWireVMark_unit : IsUnit (reciprocalWireVBaseActualRead K (fullFirstVRatio K)) := by
  rw [fullFirstVRatio, reciprocalWireVBaseActualRead_mk]
  exact isUnit_of_mul_eq_one _ _ (firstOriginalCommon_UV K)

def originalFirstWireUReciprocalActualCoefficient : FullFirstUReciprocal K →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := FullFirstUReciprocal K) (g := reciprocalWireUBaseActualRead K)
    (fullFirstURatio K) (reciprocalWireUMark_unit K)

def originalFirstWireVReciprocalActualCoefficient : FullFirstVReciprocal K →+* OldVDenseU K :=
  IsLocalization.Away.lift (S := FullFirstVReciprocal K) (g := reciprocalWireVBaseActualRead K)
    (fullFirstVRatio K) (reciprocalWireVMark_unit K)

theorem originalFirstWireUReciprocalActualCoefficient_raw (a : FirstUProduct K) :
    originalFirstWireUReciprocalActualCoefficient K (fullFirstURawRead K a) = firstOriginalUCommon K a :=
  (IsLocalization.Away.lift_eq (S := FullFirstUReciprocal K) (g := reciprocalWireUBaseActualRead K)
    (fullFirstURatio K) (reciprocalWireUMark_unit K) (firstUProductCutRead K a)).trans
      (reciprocalWireUBaseActualRead_mk K a)

theorem originalFirstWireVReciprocalActualCoefficient_raw (a : FirstUProduct K) :
    originalFirstWireVReciprocalActualCoefficient K (fullFirstVRawRead K a) = firstOriginalVCommon K a :=
  (IsLocalization.Away.lift_eq (S := FullFirstVReciprocal K) (g := reciprocalWireVBaseActualRead K)
    (fullFirstVRatio K) (reciprocalWireVMark_unit K) (firstVProductCutRead K a)).trans
      (reciprocalWireVBaseActualRead_mk K a)

#print axioms originalFirstWireUReciprocalActualCoefficient_raw
#print axioms originalFirstWireVReciprocalActualCoefficient_raw

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
