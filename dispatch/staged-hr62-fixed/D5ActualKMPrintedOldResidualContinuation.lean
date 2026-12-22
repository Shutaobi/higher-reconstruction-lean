import D5ActualKMPrintedOldVRatioReads
import D5GeoKMUniversalSixthActualOriginalPairScaling
import D5GeoKMUniversalOldUReciprocalSixthCover

/-! Both coordinates of the printed old v=1 residual pair, not
merely its quotient, agree with the u=1 continuation by the same
unit. The cleared pairs are defined on the literal D(P_u) before
inverting V; the comparison is on its actual common open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def originalKMPrintedVPairRead (j : Fin 4) : OldVDense K × OldVDense K :=
  if j.val = 3 then
    (originalKMPrintedVBaseDense K (originalKMPrintedVTail K j),
      originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2))
  else
    (originalKMPrintedVBaseDense K (oldUZ K + oldUV K ^ 2),
      originalKMPrintedVBaseDense K (originalKMPrintedVTail K j))

theorem originalKMPrintedVPairRead_native (j : Fin 4) :
    originalKMPrintedVPairRead K j =
      (actualSixthOldPairNumerator K j, actualSixthOldPairDenominator K j) := by
  by_cases h : j.val = 3
  · simp only [originalKMPrintedVPairRead, if_pos h, originalKMPrintedV_gY,
      originalKMPrintedV_suffix, actualSixthOldPairNumerator, actualSixthOldPairDenominator,
      actualSixthOldPairTail]
  · simp only [originalKMPrintedVPairRead, if_neg h, originalKMPrintedV_gY,
      originalKMPrintedV_suffix, actualSixthOldPairNumerator, actualSixthOldPairDenominator,
      actualSixthOldPairTail]

variable [CharZero K]

theorem originalKMPrintedVPairRead_continues_on_sixth (j : Fin 4) :
    (universalOldVDenseToSixth K (originalKMPrintedVPairRead K j).1,
      universalOldVDenseToSixth K (originalKMPrintedVPairRead K j).2) =
    (actualSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphNumerator K j),
      actualSixthOldPairScale K j * universalSixthBaseRead K (universalSixthGraphDenominator K j)) := by
  rw [originalKMPrintedVPairRead_native]
  exact Prod.ext (actualSixthOldPairNumerator_scaled K j) (actualSixthOldPairDenominator_scaled K j)

#print axioms originalKMPrintedVPairRead_native
#print axioms originalKMPrintedVPairRead_continues_on_sixth
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
