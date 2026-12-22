import D5ActualMixedUVResidueOnNative
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! Move the genuine signed mixed residue to the actual old common
ring used in the six-chart mixed pullback. The inputs are the
fixed reciprocal equivalence, the same Y′, and the same V/H
as in the existing original chart overlap, not chosen anew. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
theorem originalSixthMixedYPrime_reads_universal :
    firstFullWireFlipRaw K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)
        (firstVOriginalYPrimeRaw K) = universalOldVYOnSixth K := by
  rw [firstUVMixed_yPrime_factor K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)
    (originalSixthMixedRatio_mul_inv K), originalSixthMixedRaw_C]
  change universalSixthVReciprocal K ^ 2 * universalSixthBaseRead K (oldUH K) =
    universalSixthBaseRead K (oldUH K) * universalSixthVReciprocal K ^ 2
  exact mul_comm _ _

theorem originalSixthMixedYPrime_reads_oldCommon :
    exactReciprocalSixthCommonEquiv K
      (firstFullWireFlipRaw K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K)
        (firstVOriginalYPrimeRaw K)) = exactOldVDenseU_Y K := by
  rw [originalSixthMixedYPrime_reads_universal]
  exact exactSixthV_oldY_readback K

theorem originalSixthMixedU_reads_oldCommon :
    exactReciprocalSixthCommonEquiv K (originalSixthMixedRatioInv K) = exactOldVDenseU_U K :=
  exactSixthVToOldVDenseU_reciprocal K

theorem originalSixthMixedH_reads_oldCommon :
    exactReciprocalSixthCommonEquiv K (originalSixthMixedRaw K (MvPolynomial.C (oldUH K))) =
      exactOldVDenseU_Y K * exactOldVDenseU_V K ^ 2 := by
  rw [originalSixthMixedRaw_C]
  change exactReciprocalSixthCommonEquiv K (universalSixthBaseRead K (oldUH K)) = _
  rw [exactReciprocalSixthCommonEquiv_base, exactOldUBaseToVDenseU_H]

theorem originalSixthMixedYPrimeInv_reads_oldCommon :
    exactOldVDenseU_Y K * exactReciprocalSixthCommonEquiv K (originalSixthMixedYPrimeInv K) = 1 := by
  have h := congrArg (exactReciprocalSixthCommonEquiv K) (originalSixthMixedYPrime_mul_inv K)
  simpa only [map_mul, map_one, originalSixthMixedYPrime_reads_oldCommon] using h

theorem originalSixthMixedResidue_same_oldCommon :
    exactReciprocalSixthCommonEquiv K
        (-(firstUVMixedYPrimeUDet K (originalSixthMixedRaw K) (originalSixthMixedRatioInv K))) *
      exactReciprocalSixthCommonEquiv K (originalSixthMixedYPrimeInv K) =
        -(exactReciprocalSixthCommonEquiv K (originalSixthMixedHInv K)) := by
  have h := congrArg (exactReciprocalSixthCommonEquiv K) (originalSixthMixedResidue_same K)
  simpa only [map_mul, map_neg] using h

#print axioms originalSixthMixedYPrime_reads_universal
#print axioms originalSixthMixedYPrime_reads_oldCommon
#print axioms originalSixthMixedU_reads_oldCommon
#print axioms originalSixthMixedH_reads_oldCommon
#print axioms originalSixthMixedYPrimeInv_reads_oldCommon
#print axioms originalSixthMixedResidue_same_oldCommon
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
