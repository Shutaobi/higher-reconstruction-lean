import HROriginalKMAwayPresentation
import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioCut
import D5GeoKMUniversalOriginalRawResidualToFirstRatio

/-! The actual mixed raw ambient is obtained from the unchanged
same-side residual ambient by inverting exactly the first ratio.
Both ring maps here are the literal original polynomial reads. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

local instance actualRawResidualFirstBaseRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance actualRawResidualFirstPolynomialRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)

def wholeRawResidualFirstRatioDen (J : Finset (Fin 4)) : WholeRawResidualAmbient K J :=
  openRead (FirstUProduct K) J (originalRawWholeFirstRatio K)

abbrev WholeRawResidualFirstRatioOpen (J : Finset (Fin 4)) :=
  Localization.Away (wholeRawResidualFirstRatioDen K J)

private theorem wholeRawFirstPresentation_den (J : Finset (Fin 4)) :
    originalRawWholeFirstRatioPresentation K
      (originalRawWholeFirstRatioRead K (denominator (FirstUProduct K) J)) =
      denominator (FirstRawProjectiveReciprocal K) J := by
  rw [originalRawWholeFirstRatioPresentation_read, denominator, map_prod]
  simp only [MvPolynomial.map_X, denominator]

def wholeRawResidualFirstRatioOpenEquiv (J : Finset (Fin 4)) :
    WholeRawResidualFirstRatioOpen K J ≃+* ActualRawMixedFrameAmbient K J :=
  HROriginalKMAwayPresentation.multiplyAwayPresentation
    (A := FirstOriginalReciprocalRawFour K) (B := FirstRawReciprocalFourAmbient K)
    (originalRawWholeFirstRatio K) (denominator (FirstUProduct K) J) (originalRawWholeFirstRatioPresentation K)
    (denominator (FirstRawProjectiveReciprocal K) J) (wholeRawFirstPresentation_den K J)

theorem wholeRawResidualFirstRatioOpenEquiv_original (J : Finset (Fin 4)) (a : FirstOriginalReciprocalRawFour K) :
    wholeRawResidualFirstRatioOpenEquiv K J
      (algebraMap (WholeRawResidualAmbient K J) (WholeRawResidualFirstRatioOpen K J)
        (openRead (FirstUProduct K) J a)) =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.map (firstRawProjectiveRead K) a) := by
  have h := HROriginalKMAwayPresentation.multiplyAwayPresentation_read
    (A := FirstOriginalReciprocalRawFour K) (B := FirstRawReciprocalFourAmbient K)
    (originalRawWholeFirstRatio K) (denominator (FirstUProduct K) J) (originalRawWholeFirstRatioPresentation K)
    (denominator (FirstRawProjectiveReciprocal K) J) (wholeRawFirstPresentation_den K J) a
  exact h.trans (congrArg (openRead (FirstRawProjectiveReciprocal K) J)
    (originalRawWholeFirstRatioPresentation_read K a))

theorem wholeRawResidualFirstRatioOpenEquiv_comp (J : Finset (Fin 4)) :
    (wholeRawResidualFirstRatioOpenEquiv K J).toRingHom.comp
      (algebraMap (WholeRawResidualAmbient K J) (WholeRawResidualFirstRatioOpen K J)) =
      actualRawResidualToFirstRatio K J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  apply RingHom.ext
  intro a
  change wholeRawResidualFirstRatioOpenEquiv K J
    (algebraMap (WholeRawResidualAmbient K J) (WholeRawResidualFirstRatioOpen K J)
      (openRead (FirstUProduct K) J a)) = actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J a)
  rw [wholeRawResidualFirstRatioOpenEquiv_original, actualRawResidualToFirstRatio_read]

#print axioms wholeRawResidualFirstRatioOpenEquiv_original
#print axioms wholeRawResidualFirstRatioOpenEquiv_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
