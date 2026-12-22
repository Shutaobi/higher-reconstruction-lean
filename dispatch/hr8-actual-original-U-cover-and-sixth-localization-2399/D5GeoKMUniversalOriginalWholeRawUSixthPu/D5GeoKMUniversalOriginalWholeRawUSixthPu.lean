import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMUniversalOriginalRawWholeUToCommonComparison
import HROriginalKMAwayPresentation

/-! The literal P_u principal in every entire raw original u frame
is the actual sixth graph in its corresponding alternate projective
frame. The original graph kernel is formed before P_u or V is
inverted; original coefficient and residual generator reads agree. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance rawWholeUPuCoverAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawWholeUPuCoverGraphRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

private def rawWholeUPuCoverCutEquiv (f : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false f ≃+* FirstURawWholeFrameCut K (actualSixthRelativeFrameFlip f) :=
  Ideal.quotEquivOfEq (firstURawWholeDense_original_common_kernel K f).symm

private theorem rawWholeUPuCoverCutEquiv_read (f : Fin 4 → Bool) (x : FirstOriginalReciprocalRawFour K) :
    rawWholeUPuCoverCutEquiv K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x) =
      ActualGraphCut.cutRead (firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f)) x :=
  Ideal.quotEquivOfEq_mk _ _

def originalWholeRawUSixthPuMark (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K false f :=
  ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (firstURawWholePuDen K)

private def rawWholeUPuCoverLocalizationEquiv (f : Fin 4 → Bool) :
    Localization.Away (originalWholeRawUSixthPuMark K f) ≃+*
      FirstURawWholeFrameCutPu K (actualSixthRelativeFrameFlip f) :=
  HROriginalKMAwayPresentation.transportAway (rawWholeUPuCoverCutEquiv K f) (originalWholeRawUSixthPuMark K f)
    (ActualGraphCut.cutRead (firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f)) (firstURawWholePuDen K))
    (rawWholeUPuCoverCutEquiv_read K f (firstURawWholePuDen K))

private theorem rawWholeUPuCoverLocalizationEquiv_read (f : Fin 4 → Bool) (x : FirstOriginalReciprocalRawFour K) :
    rawWholeUPuCoverLocalizationEquiv K f
      (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x)) =
    firstURawWholeFrameCutPuRead K (actualSixthRelativeFrameFlip f) x := by
  let E := rawWholeUPuCoverCutEquiv K f
  let y := ActualGraphCut.cutRead (firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f)) (firstURawWholePuDen K)
  have h := HROriginalKMAwayPresentation.transportAway_read E (originalWholeRawUSixthPuMark K f) y
    (rawWholeUPuCoverCutEquiv_read K f (firstURawWholePuDen K))
    (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x)
  exact h.trans (congrArg (algebraMap (FirstURawWholeFrameCut K (actualSixthRelativeFrameFlip f))
    (FirstURawWholeFrameCutPu K (actualSixthRelativeFrameFlip f))) (rawWholeUPuCoverCutEquiv_read K f x))

def originalWholeRawUSixthPuEquiv (f : Fin 4 → Bool) :
    Localization.Away (originalWholeRawUSixthPuMark K f) ≃+*
      SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) :=
  (rawWholeUPuCoverLocalizationEquiv K f).trans (firstURawWholeFrameCutPuEquiv K (actualSixthRelativeFrameFlip f))

def originalWholeRawUSixthPuRead (f : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false f →+* SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f) :=
  (originalWholeRawUSixthPuEquiv K f).toRingHom.comp
    (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f)))

theorem originalWholeRawUSixthPuRead_mk (f : Fin 4 → Bool) (x : FirstOriginalReciprocalRawFour K) :
    originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x) =
      firstURawOnPuLocalizedRead K (actualSixthRelativeFrameFlip f) (firstURawWholePuMap K x) := by
  change firstURawWholeFrameCutPuEquiv K (actualSixthRelativeFrameFlip f)
    (rawWholeUPuCoverLocalizationEquiv K f
      (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x))) = _
  rw [rawWholeUPuCoverLocalizationEquiv_read]
  exact firstURawWholeFrameCutPuEquiv_ambient K (actualSixthRelativeFrameFlip f) x

theorem originalWholeRawUSixthPuRead_C (f : Fin 4 → Bool) (a : FirstUProduct K) :
    originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a)) =
      algebraMap (OldUPrincipal K) (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
        (oldUPrincipalRead K (firstURawToChart K a)) := by
  change firstURawWholeFrameCutPuEquiv K (actualSixthRelativeFrameFlip f)
    (rawWholeUPuCoverLocalizationEquiv K f
      (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a)))) = _
  rw [rawWholeUPuCoverLocalizationEquiv_read]
  exact firstURawWholeFrameCutPuEquiv_C K (actualSixthRelativeFrameFlip f) a

theorem originalWholeRawUSixthPuRead_X (f : Fin 4 → Bool) (j : Fin 4) :
    originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j)) =
      ReciprocalFrame.localizedRead (universalSixthGraphRatio K) (actualSixthRelativeFrameFlip f) (MvPolynomial.X j) := by
  change firstURawWholeFrameCutPuEquiv K (actualSixthRelativeFrameFlip f)
    (rawWholeUPuCoverLocalizationEquiv K f
      (algebraMap (OriginalRawFrameClosureRing K false f) (Localization.Away (originalWholeRawUSixthPuMark K f))
        (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.X j)))) = _
  rw [rawWholeUPuCoverLocalizationEquiv_read]
  exact firstURawWholeFrameCutPuEquiv_X K (actualSixthRelativeFrameFlip f) j

#print axioms originalWholeRawUSixthPuEquiv
#print axioms originalWholeRawUSixthPuRead_mk
#print axioms originalWholeRawUSixthPuRead_C
#print axioms originalWholeRawUSixthPuRead_X

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
