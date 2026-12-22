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

theorem originalWholeRawUSixthVOpen_dense (f : Fin 4 → Bool) :
    ((exactReciprocalSixthCommonEquiv K).toRingHom.comp
      ((actualSixthAlternateVOpenEquiv K (actualSixthRelativeFrameFlip f)).toRingHom.comp
        (algebraMap (SixthActualAlternateLocalization K (actualSixthRelativeFrameFlip f))
          (ActualSixthAlternateVOpen K (actualSixthRelativeFrameFlip f))))).comp
      (originalWholeRawUSixthPuRead K f) = (firstOriginalUFrameCommon_read K f).kerLift := by
  let e := exactReciprocalSixthCommonEquiv K
  let g := actualSixthRelativeFrameFlip f
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro x
  change e (actualSixthAlternateVOpenEquiv K g
      (algebraMap (SixthActualAlternateLocalization K g) (ActualSixthAlternateVOpen K g)
        (originalWholeRawUSixthPuRead K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) x)))) =
    (firstOriginalUFrameCommon_read K f).kerLift (Ideal.Quotient.mk (RingHom.ker (firstOriginalUFrameCommon_read K f)) x)
  rw [actualSixthAlternateVOpenEquiv_read, originalWholeRawUSixthPuRead_mk,
    originalWholeRawUSixthAmbient_toCommon, RingHom.kerLift_mk,
    firstURawWholeDense_original_common]
  exact DFunLike.congr_fun (exactReciprocal_oldV_roundtrip K) (firstOriginalUFrameCommon_read K f x)

#print axioms originalWholeRawUSixthVOpen_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
