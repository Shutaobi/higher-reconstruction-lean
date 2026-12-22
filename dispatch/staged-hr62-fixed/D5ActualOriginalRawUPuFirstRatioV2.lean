import HROriginalKMRawUCoverNativeOpens
import D5ActualOriginalOldPuNativeDilation

/-! The first printed projective ratio on the very same original Pu
entry is the old coefficient V. Its native dilation has weight -1;
this is independent of the four residual printed ratios. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalWholeRawUSixthPuRead_firstRatio (f : Fin 4 → Bool) :
    originalWholeRawUSixthPuRead K f
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f)
        (originalRawWholeFirstRatio K)) =
    algebraMap (OldUPrincipal K)
      (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
      (oldUBaseToPu K (oldUV K)) := by
  rw [originalRawWholeFirstRatio, firstFullWireRatio, originalWholeRawUSixthPuRead_C,
    firstURawToChart_C, oldUBaseToPu, RingHom.comp_apply]

theorem originalOldPuNativeDilation_firstRatio (s : Kˣ) :
    originalOldPuNativeDilation K s (oldUBaseToPu K (oldUV K)) =
      oldUBaseToPu K (MvPolynomial.C ((s⁻¹ : Kˣ) : K)) *
        oldUBaseToPu K (oldUV K) := by
  rw [originalOldPuNativeDilation_read, originalOldPuBaseDilation_V, map_mul]

#print axioms originalWholeRawUSixthPuRead_firstRatio
#print axioms originalOldPuNativeDilation_firstRatio

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
