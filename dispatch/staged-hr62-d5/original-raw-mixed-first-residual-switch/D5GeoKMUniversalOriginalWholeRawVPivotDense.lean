import D5GeoKMUniversalOriginalWholeRawVPivotPrincipal

/-! The literal principal restriction through a named original v chart
has the very same reading in the old dense common ring. Equality is
checked on every raw ambient polynomial and then on the original
kernel quotient. -/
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

private theorem actualPivotReading_in_oldV (f : Fin 4 → Bool) (r : Fin 5) (a : ResidualAmbient K) :
    localizedResidualSigma K r (actualOriginalVChangingSlots f r)
      (localizedAmbientPivotRead K r (actualOriginalVChangingSlots f r)
        (ambientProjectiveSwitch K (actualOriginalVChangingSlots f r)
          (ambientOpen K (actualOriginalVChangingSlots f r) a))) =
      actualOriginalVFrameRead K f a := by
  let J := actualOriginalVChangingSlots f r
  let b : AmbientOverlap K J := ambientProjectiveSwitch K J (ambientOpen K J a)
  have h := DFunLike.congr_fun (localizedGraphGamma_factor_pivot K r J) b
  change localizedGraphGamma K r J b =
    localizedResidualSigma K r J (localizedAmbientPivotRead K r J b) at h
  have g := DFunLike.congr_fun (actualOriginalVFrame_graph_overlap_read K f r) a
  change localizedGraphGamma K r J b = actualOriginalVFrameRead K f a at g
  exact h.symm.trans g

theorem originalWholeRawVPivotToOldDense_reads (f : Fin 4 → Bool) (r : Fin 5)
    (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVPivotToOldDense K f r
       (originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
      firstOriginalVFrameCommon_read K f a := by
  have h := congrArg (originalWholeRawVPivotToOldDense K f r) (originalWholeRawVPivotRead_mk K f r a)
  have g := congrArg (exactOldVDenseURead K)
    (actualPivotReading_in_oldV K f r (firstVWholeRawFrameNormalizedMap K a))
  have e := DFunLike.congr_fun (firstVWholeRawDense_original_common K f) a
  exact h.trans (g.trans e)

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
