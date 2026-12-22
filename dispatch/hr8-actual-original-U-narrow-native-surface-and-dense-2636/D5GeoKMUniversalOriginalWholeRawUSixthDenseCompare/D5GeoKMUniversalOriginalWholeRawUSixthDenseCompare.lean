import D5GeoKMUniversalSixthActualAlternateVOpen
import D5GeoKMUniversalOriginalWholeRawUSixthPu

/-! The actual whole raw u-frame, then P_u alternate, then V open
reads the exact fixed old dense graph; both old partners see all
original raw polynomials, not only the coefficient ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalUAltDenseAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalUAltDenseWholeRing (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))
local instance originalUAltDenseOldTargetRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance originalUAltDenseAlternateRing (g : Fin 4 → Bool) :
    CommRing (SixthActualAlternateLocalization K g) :=
  inferInstanceAs (CommRing (Localization.Away (ReciprocalFrame.flipDenominator (universalSixthGraphRatio K) g)))
local instance originalUAltDenseVOpenRing (g : Fin 4 → Bool) :
    CommRing (ActualSixthAlternateVOpen K g) :=
  inferInstanceAs (CommRing (Localization.Away (actualSixthAlternateVmark K g)))

private theorem actualSixthAlternateToCommon_localized (f : Fin 4 → Bool)
    (x : MvPolynomial (Fin 4) (OldUPrincipal K)) :
    sixthActualAlternateToCommon K f (ReciprocalFrame.localizedRead (universalSixthGraphRatio K) f x) =
      sixthActualAlternateDenseRead K f x := by
  have h : sixthActualAlternateClosureEquiv K f (Ideal.Quotient.mk (RingHom.ker (sixthActualAlternateDenseRead K f)) x) =
      ReciprocalFrame.localizedRead (universalSixthGraphRatio K) f x := by
    change ReciprocalFrame.closureRingEquiv (universalSixthGraphRatio K) f (oldUPrincipalVRead K)
      (sixthActualDense_ratio_isUnit K) (oldUPrincipalVRead_injective K) (Ideal.Quotient.mk _ _) = _
    rw [ReciprocalFrame.closureRingEquiv_mk]
  exact (congrArg (sixthActualAlternateToCommon K f) h).symm.trans (sixthActualAlternateToCommon_ambient K f x)

private theorem originalWholeRawUSixthAmbient_toCommon (f : Fin 4 → Bool) (x : FirstOriginalReciprocalRawFour K) :
    sixthActualAlternateToCommon K (actualSixthRelativeFrameFlip f)
      (firstURawOnPuLocalizedRead K (actualSixthRelativeFrameFlip f) (firstURawWholePuMap K x)) =
    firstURawWholeDenseRead K (actualSixthRelativeFrameFlip f) x :=
  actualSixthAlternateToCommon_localized K (actualSixthRelativeFrameFlip f)
    (firstURawOnPuAmbientMap K (firstURawWholePuMap K x))

private def originalWholeRawUSixthVOpen_intoDense (g : Fin 4 → Bool) :
    ActualSixthAlternateVOpen K g →+* OldVDenseU K :=
  (exactReciprocalSixthCommonEquiv K).toRingHom.comp (actualSixthAlternateVOpenEquiv K g).toRingHom

private theorem originalWholeRawUSixthVOpen_readAlt (g : Fin 4 → Bool) (z : SixthActualAlternateLocalization K g) :
    originalWholeRawUSixthVOpen_intoDense K g
      (algebraMap (SixthActualAlternateLocalization K g) (ActualSixthAlternateVOpen K g) z) =
    exactReciprocalSixthCommonEquiv K (sixthActualAlternateToCommon K g z) := by
  change exactReciprocalSixthCommonEquiv K (actualSixthAlternateVOpenEquiv K g
    (algebraMap (SixthActualAlternateLocalization K g) (ActualSixthAlternateVOpen K g) z)) = _
  rw [actualSixthAlternateVOpenEquiv_read]

private def originalWholeRawUSixthVOpen_path (f : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K false f →+* OldVDenseU K :=
  (originalWholeRawUSixthVOpen_intoDense K (actualSixthRelativeFrameFlip f)).comp
    ((algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
      (ActualSixthAlternateVOpen K (actualSixthRelativeFrameFlip f))).comp (originalWholeRawUSixthPuRead K f))

private theorem originalWholeRawUSixthVOpen_path_mk (f : Fin 4 → Bool) (x : FirstOriginalReciprocalRawFour K) :
    originalWholeRawUSixthVOpen_path K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x) =
      firstOriginalUFrameCommon_read K f x := by
  let g := actualSixthRelativeFrameFlip f
  change originalWholeRawUSixthVOpen_intoDense K g
    (algebraMap (SixthActualAlternateLocalization K g) (ActualSixthAlternateVOpen K g)
      (originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x))) = _
  rw [originalWholeRawUSixthVOpen_readAlt, originalWholeRawUSixthPuRead_mk,
    originalWholeRawUSixthAmbient_toCommon, firstURawWholeDense_original_common]
  exact DFunLike.congr_fun (exactReciprocal_oldV_roundtrip K) (firstOriginalUFrameCommon_read K f x)

theorem originalWholeRawUSixthVOpen_dense (f : Fin 4 → Bool) :
    ((exactReciprocalSixthCommonEquiv K).toRingHom.comp
      ((actualSixthAlternateVOpenEquiv K (actualSixthRelativeFrameFlip f)).toRingHom.comp
        (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
          (ActualSixthAlternateVOpen K (actualSixthRelativeFrameFlip f))))).comp
      (originalWholeRawUSixthPuRead K f) = (firstOriginalUFrameCommon_read K f).kerLift := by
  change originalWholeRawUSixthVOpen_path K f = (firstOriginalUFrameCommon_read K f).kerLift
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  exact (originalWholeRawUSixthVOpen_path_mk K f x).trans
    (RingHom.kerLift_mk (firstOriginalUFrameCommon_read K f) x).symm

#print axioms originalWholeRawUSixthVOpen_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
