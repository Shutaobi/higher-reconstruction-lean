import D5GeoKMUniversalOriginalWholeRawVPivotCover
import D5GeoKMUniversalOriginalRawSameSideResidualPrincipal
import D5GeoKMUniversalOriginalRawSameSideResidualCut
import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedCutCocycle
import HROriginalKMAwayPresentation

/-! The whole raw v normalization identifies every original residual
principal and its exact graph overlap, with no first-ratio inversion.
The change of carrier is induced by the same literal marked ratio
product, not a comparison after restricting to the dense open. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal UniversalResidual OriginalRatioAmbient RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawVResidAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance originalRawVResidCutRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K true f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K true f))

private abbrev rawVSlotProduct (J : Finset (Fin 4)) : FirstOriginalReciprocalRawFour K :=
  RawProjectiveMixedSwitch.denominator (FirstUProduct K) J

private abbrev rawVCutProduct (f : Fin 4 → Bool) (J : Finset (Fin 4)) : OriginalRawFrameClosureRing K true f :=
  ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) (rawVSlotProduct K J)

private abbrev normalizedVCutProduct (f : Fin 4 → Bool) (J : Finset (Fin 4)) : ActualOriginalVFrameCut K f :=
  ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (switchDenominator K J)

omit [CharZero K] in
private theorem rawVSlotProduct_read (J : Finset (Fin 4)) :
    firstVWholeRawFrameNormalizedMap K (rawVSlotProduct K J) = switchDenominator K J := by
  rw [firstVWholeRawFrameNormalizedMap, rawVSlotProduct, RawProjectiveMixedSwitch.denominator, switchDenominator, map_prod]
  simp only [MvPolynomial.map_X]

theorem originalWholeRawVNormalizedEquiv_slots (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    originalWholeRawVNormalizedEquiv K f (rawVCutProduct K f J) = normalizedVCutProduct K f J :=
  (originalWholeRawVNormalizedEquiv_mk K f (rawVSlotProduct K J)).trans
    (congrArg (ActualGraphCut.cutRead (actualOriginalVFrameRead K f)) (rawVSlotProduct_read K J))

private def originalWholeRawVResidualOpenTransport (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    Localization.Away (rawVCutProduct K f J) ≃+* ActualGraphCut.CutAway (actualOriginalVFrameRead K f) (switchDenominator K J) :=
  HROriginalKMAwayPresentation.transportAway (originalWholeRawVNormalizedEquiv K f)
    (rawVCutProduct K f J) (normalizedVCutProduct K f J) (originalWholeRawVNormalizedEquiv_slots K f J)

def originalWholeRawVResidualNormalize (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    WholeRawSameSideCut K true f J ≃+* OriginalVActualFrameLocalizedCut K f J :=
  ((wholeRawSameSideCutPrincipalEquiv K true f J).trans (originalWholeRawVResidualOpenTransport K f J)).trans
    (originalVActualFrameLocalizedCutOwnEquiv K f J).symm

private theorem originalWholeRawVResidualOpenTransport_mk (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVResidualOpenTransport K f J
      (algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (rawVCutProduct K f J))
        (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)) =
      algebraMap (ActualOriginalVFrameCut K f)
        (ActualGraphCut.CutAway (actualOriginalVFrameRead K f) (switchDenominator K J))
        (ActualGraphCut.cutRead (actualOriginalVFrameRead K f) (firstVWholeRawFrameNormalizedMap K a)) := by
  have h := HROriginalKMAwayPresentation.transportAway_read (originalWholeRawVNormalizedEquiv K f)
    (rawVCutProduct K f J) (normalizedVCutProduct K f J) (originalWholeRawVNormalizedEquiv_slots K f J)
    (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a)
  exact h.trans (congrArg
    (algebraMap (ActualOriginalVFrameCut K f) (ActualGraphCut.CutAway (actualOriginalVFrameRead K f) (switchDenominator K J)))
    (originalWholeRawVNormalizedEquiv_mk K f a))

theorem originalWholeRawVResidualNormalize_read (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    originalWholeRawVResidualNormalize K f J
      (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) (openRead (FirstUProduct K) J a)) =
    originalVActualFrameLocalizedCutMk K f J (ambientOpen K J (firstVWholeRawFrameNormalizedMap K a)) := by
  let e := originalVActualFrameLocalizedCutOwnEquiv K f J
  apply e.injective
  change e (e.symm (originalWholeRawVResidualOpenTransport K f J
    (wholeRawSameSideCutPrincipalEquiv K true f J
      (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) (openRead (FirstUProduct K) J a))))) = _
  have hp : wholeRawSameSideCutPrincipalEquiv K true f J
      (ActualGraphCut.cutRead (wholeRawSameSideDense K true f J) (openRead (FirstUProduct K) J a)) =
    algebraMap (OriginalRawFrameClosureRing K true f) (Localization.Away (rawVCutProduct K f J))
      (ActualGraphCut.cutRead (firstOriginalVFrameCommon_read K f) a) :=
    wholeRawSameSideCutPrincipalEquiv_mk K true f J a
  rw [RingEquiv.apply_symm_apply, hp]
  exact (originalWholeRawVResidualOpenTransport_mk K f J a).trans
    (originalVActualFrameLocalizedCutOwnEquiv_read K f J (firstVWholeRawFrameNormalizedMap K a)).symm

#print axioms originalWholeRawVNormalizedEquiv_slots
#print axioms originalWholeRawVResidualNormalize
#print axioms originalWholeRawVResidualNormalize_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
