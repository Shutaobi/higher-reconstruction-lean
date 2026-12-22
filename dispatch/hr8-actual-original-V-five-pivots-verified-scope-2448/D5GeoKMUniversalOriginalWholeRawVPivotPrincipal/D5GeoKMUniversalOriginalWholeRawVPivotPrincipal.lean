import D5GeoKMUniversalOriginalWholeRawVPivotCover
import D5GeoKMUniversalOriginalVFrameActualPivotOverlap
import HROriginalKMAwayPresentation

/-! In an entire original raw v frame the literal product-of-switched-slots
open is the corresponding native named v pivot open. This compares the original
raw ambient map, not only the normalized dense coefficients, and does not
invert the first ratio or P_v separately. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance wholeRawVPivotPrincipalAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance wholeRawVPivotPrincipalCutRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

private abbrev normalizedRawVPivotMark (f : Fin 4 → Bool) (r : Fin 5) : ActualOriginalVFrameCut K f :=
  ActualGraphCut.cutRead (actualOriginalVFrameRead K f)
    (switchDenominator K (actualOriginalVChangingSlots f r))

private theorem normalizedRawVPivotMark_read (f : Fin 4 → Bool) (r : Fin 5) :
    originalWholeRawVNormalizedEquiv K f (originalWholeRawVPivotDen K f r) =
      normalizedRawVPivotMark K f r :=
  (originalWholeRawVNormalizedEquiv_Den K f r).trans (actualOriginalVFramePivotDenominator_switch K f r)

private def wholeRawVPivotToNormalized (f : Fin 4 → Bool) (r : Fin 5) :
    Localization.Away (originalWholeRawVPivotDen K f r) ≃+* ActualOriginalVFramePivotOpen K f r :=
  HROriginalKMAwayPresentation.transportAway (originalWholeRawVNormalizedEquiv K f)
    (originalWholeRawVPivotDen K f r) (normalizedRawVPivotMark K f r) (normalizedRawVPivotMark_read K f r)

private theorem wholeRawVPivotToNormalized_read (f : Fin 4 → Bool) (r : Fin 5)
    (a : FirstOriginalReciprocalRawFour K) :
    wholeRawVPivotToNormalized K f r
      (algebraMap (OriginalRawFrameClosureRing K true f)
        (Localization.Away (originalWholeRawVPivotDen K f r))
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
      actualOriginalVFramePivotOpenRead K f r
        (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (firstVWholeRawFrameNormalizedMap K a)) := by
  have h := HROriginalKMAwayPresentation.transportAway_read (originalWholeRawVNormalizedEquiv K f)
    (originalWholeRawVPivotDen K f r) (normalizedRawVPivotMark K f r) (normalizedRawVPivotMark_read K f r)
    (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)
  exact h.trans (congrArg (actualOriginalVFramePivotOpenRead K f r)
    (originalWholeRawVNormalizedEquiv_mk K f a))

def originalWholeRawVPivotEquiv (f : Fin 4 → Bool) (r : Fin 5) :
    Localization.Away (originalWholeRawVPivotDen K f r) ≃+*
      SwitchedPivot K r (actualOriginalVChangingSlots f r) :=
  (wholeRawVPivotToNormalized K f r).trans (actualOriginalVFramePivotTransition K f r)

def originalWholeRawVPivotRead (f : Fin 4 → Bool) (r : Fin 5) :
    OriginalRawFrameClosureRing K true f →+* SwitchedPivot K r (actualOriginalVChangingSlots f r) :=
  (originalWholeRawVPivotEquiv K f r).toRingHom.comp
    (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (originalWholeRawVPivotDen K f r)))

theorem originalWholeRawVPivotRead_mk (f : Fin 4 → Bool) (r : Fin 5)
    (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVPivotRead K f r (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a) =
      localizedAmbientPivotRead K r (actualOriginalVChangingSlots f r)
        (ambientProjectiveSwitch K (actualOriginalVChangingSlots f r)
          (ambientOpen K (actualOriginalVChangingSlots f r) (firstVWholeRawFrameNormalizedMap K a))) := by
  change actualOriginalVFramePivotTransition K f r (wholeRawVPivotToNormalized K f r
    (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (originalWholeRawVPivotDen K f r))
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a))) = _
  rw [wholeRawVPivotToNormalized_read]
  exact actualOriginalVFramePivotTransition_ambient K f r (firstVWholeRawFrameNormalizedMap K a)

theorem originalWholeRawVPivotRead_C (f : Fin 4 → Bool) (r : Fin 5) (a : FirstUProduct K) :
    originalWholeRawVPivotRead K f r
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.C a)) =
      universalSwitchedOldBase K r (actualOriginalVChangingSlots f r) (firstVRawToOldV K a) := by
  change actualOriginalVFramePivotTransition K f r (wholeRawVPivotToNormalized K f r
    (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (originalWholeRawVPivotDen K f r))
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.C a)))) = _
  rw [wholeRawVPivotToNormalized_read, firstVWholeRawFrameNormalizedMap, MvPolynomial.map_C]
  exact actualOriginalVFramePivotTransition_old K f r (firstVRawToOldV K a)

theorem originalWholeRawVPivotRead_X (f : Fin 4 → Bool) (r : Fin 5) (j : Fin 4) :
    originalWholeRawVPivotRead K f r
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (MvPolynomial.X j)) =
      localizedAmbientPivotRead K r (actualOriginalVChangingSlots f r)
        (ambientProjectiveSwitch K (actualOriginalVChangingSlots f r)
          (ambientOpen K (actualOriginalVChangingSlots f r) (MvPolynomial.X j))) := by
  rw [originalWholeRawVPivotRead_mk, firstVWholeRawFrameNormalizedMap, MvPolynomial.map_X]

#print axioms originalWholeRawVPivotEquiv
#print axioms originalWholeRawVPivotRead_mk
#print axioms originalWholeRawVPivotRead_C
#print axioms originalWholeRawVPivotRead_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
