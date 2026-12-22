import D5GeoKMUniversalOriginalWholeRawUSixthPu
import D5ActualKMPrintedOldPuClearedReads

/-! For the actual original standard u-frame, each one of the four
ambient residual polynomial variables reads as its literal printed Pu
ratio, on the exact existing map from the raw graph closure. No separate
conjugation, ring identification or global marked action is assumed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalWholeRawUSixthPuRead_standard_residual (j : Fin 4) :
    originalWholeRawUSixthPuRead K actualSixthStandardFrame
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K actualSixthStandardFrame)
        (MvPolynomial.X j)) =
    algebraMap (OldUPrincipal K)
      (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip actualSixthStandardFrame))
      (originalKMPrintedPuRatio K j) := by
  rw [originalWholeRawUSixthPuRead_X, originalKMPrintedPu_ratio_native]
  exact ReciprocalFrame.localizedRead_X_unflipped
    (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip actualSixthStandardFrame) j
    (by simp [actualSixthRelativeFrameFlip])

#print axioms originalWholeRawUSixthPuRead_standard_residual

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
