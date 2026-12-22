import D5GeoKMUniversalOriginalWholeRawVPivotCover
import D5GeoKMUniversalOriginalRawFrameActualDenseSpecOpen
import D5GeoKMUniversalOriginalVFrameActualOldCommon

/-! Normalizing an entire raw original v frame preserves its actual
dense first-product ring arrow exactly, before using any named pivot.
Both dense open immersions are the maps from the same old common ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawVNormCommonAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawVNormCommonOriginalRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

def originalWholeRawVNormalizedCommonRead (f : Fin 4 → Bool) : ActualOriginalVFrameCut K f →+* OldVDenseU K :=
  (ActualOriginalVFrameCommon.equiv K f).toRingHom.comp (ActualOriginalVFrameCommon.productRead K f)

theorem originalWholeRawVNormalizedCommon_read_mk (f : Fin 4 → Bool) (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVNormalizedCommonRead K f
      (originalWholeRawVNormalizedEquiv K f (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
      firstOriginalVFrameCommon_read K f a := by
  rw [originalWholeRawVNormalizedEquiv_mk]
  have h := ActualOriginalVFrameCommon.equiv_ambient K f (firstVWholeRawFrameNormalizedMap K a)
  have e := DFunLike.congr_fun (firstVWholeRawDense_original_common K f) a
  exact h.trans e

theorem originalWholeRawVNormalizedCommon_commutes (f : Fin 4 → Bool) :
    (originalWholeRawVNormalizedCommonRead K f).comp (originalWholeRawVNormalizedEquiv K f).toRingHom =
      originalRawDenseNativeRingRead K true f := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalWholeRawVNormalizedCommonRead K f
      (originalWholeRawVNormalizedEquiv K f (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
    (firstOriginalVFrameCommon_read K f).kerLift (Ideal.Quotient.mk (RingHom.ker (firstOriginalVFrameCommon_read K f)) a)
  rw [RingHom.kerLift_mk]
  exact originalWholeRawVNormalizedCommon_read_mk K f a

#print axioms originalWholeRawVNormalizedCommon_read_mk
#print axioms originalWholeRawVNormalizedCommon_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
