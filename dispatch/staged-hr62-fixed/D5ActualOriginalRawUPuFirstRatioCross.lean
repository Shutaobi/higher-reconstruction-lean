import D5ActualOriginalRawUPuFirstRatio

/-! On the original full Pu entry the first marked projective
coordinate is the reciprocal of the Katz--Morrison first blow-up
ratio: V(X-P)=Y-S. This is a cleared read in the existing raw
closure, with the original X-P and Y-S, not a new fraction field. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalWholeRawUSixthPuRead_firstRatio_cross (f : Fin 4 → Bool) :
    originalWholeRawUSixthPuRead K f
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (originalRawWholeFirstRatio K)) *
    originalWholeRawUSixthPuRead K f
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (firstUProdA K))) =
    originalWholeRawUSixthPuRead K f
      (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C (firstUProdB K))) := by
  have hB : firstURawToChart K (firstUProdB K) = oldUCoeff K (oldUV K) * oldUA K := by
    rw [firstUProdB, map_sub, firstURawToChart_Y, firstURawToChart_C, add_sub_cancel_right]
  simp only [originalWholeRawUSixthPuRead_firstRatio, originalWholeRawUSixthPuRead_C,
    firstURawToChart_A, hB, oldUBaseToPu, RingHom.comp_apply, map_mul]

#print axioms originalWholeRawUSixthPuRead_firstRatio_cross
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
