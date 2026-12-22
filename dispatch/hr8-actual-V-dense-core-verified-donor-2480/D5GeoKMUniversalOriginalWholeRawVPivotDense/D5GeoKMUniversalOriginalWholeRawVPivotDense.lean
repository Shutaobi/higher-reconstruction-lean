import D5GeoKMUniversalOriginalWholeRawVPivotPrincipal
import D5GeoKMUniversalOriginalVFramePivotDenseCore

/-! The literal principal restriction through the actual original named
v pivot agrees on the whole original kernel quotient with reading it
directly in the old dense common ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalWholeRawVPivotDenseAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalWholeRawVPivotDenseQuotRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

def originalWholeRawVPivotToOldDense (f : Fin 4 → Bool) (r : Fin 5) :
    SwitchedPivot K r (actualOriginalVChangingSlots f r) →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (localizedResidualSigma K r (actualOriginalVChangingSlots f r))

private theorem originalVPivotReadDense_onNormalized (f : Fin 4 → Bool) (r : Fin 5) (a : ResidualAmbient K) :
    originalWholeRawVPivotToOldDense K f r
      (localizedAmbientPivotRead K r (actualOriginalVChangingSlots f r) (originalVFramePivotLocalizedAmbient K f r a)) =
      exactOldVDenseURead K (actualOriginalVFrameRead K f a) :=
  congrArg (exactOldVDenseURead K) (originalVFramePivotLocalizedAmbient_oldDense K f r a)

theorem originalWholeRawVPivotToOldDense_reads (f : Fin 4 → Bool) (r : Fin 5)
    (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVPivotToOldDense K f r
       (originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
      firstOriginalVFrameCommon_read K f a := by
  let J := actualOriginalVChangingSlots f r
  let oldRead : SwitchedPivot K r J →+* OldVDenseU K := originalWholeRawVPivotToOldDense K f r
  let a₀ : ResidualAmbient K := firstVWholeRawFrameNormalizedMap K a
  let w : SwitchedPivot K r J := localizedAmbientPivotRead K r J (originalVFramePivotLocalizedAmbient K f r a₀)
  have h₁ : originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a) = w :=
    originalWholeRawVPivotRead_mk K f r a
  have h₂ : oldRead w = exactOldVDenseURead K (actualOriginalVFrameRead K f a₀) :=
    originalVPivotReadDense_onNormalized K f r a₀
  have h₃ : exactOldVDenseURead K (actualOriginalVFrameRead K f a₀) = firstOriginalVFrameCommon_read K f a :=
    DFunLike.congr_fun (firstVWholeRawDense_original_common K f) a
  exact (congrArg oldRead h₁).trans (h₂.trans h₃)

theorem originalWholeRawVPivotToOldDense_commutes (f : Fin 4 → Bool) (r : Fin 5) :
    (originalWholeRawVPivotToOldDense K f r).comp (originalWholeRawVPivotRead K f r) =
      (firstOriginalVFrameCommon_read K f).kerLift := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalWholeRawVPivotToOldDense K f r
      (originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
    (firstOriginalVFrameCommon_read K f).kerLift (Ideal.Quotient.mk (RingHom.ker (firstOriginalVFrameCommon_read K f)) a)
  rw [RingHom.kerLift_mk]
  exact originalWholeRawVPivotToOldDense_reads K f r a

#print axioms originalWholeRawVPivotToOldDense_reads
#print axioms originalWholeRawVPivotToOldDense_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
