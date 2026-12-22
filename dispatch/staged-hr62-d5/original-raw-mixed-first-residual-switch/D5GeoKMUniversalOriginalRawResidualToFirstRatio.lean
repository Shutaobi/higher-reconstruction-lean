import D5GeoKMRawProjectiveResidualCoefficientMap
import D5GeoKMUniversalOriginalRawSameSideResidualDense
import D5GeoKMUniversalOriginalRawMixedFrameAnchorOriented

/-! The actual raw same-side residual overlap restricts to its mixed
overlap by localizing the original first coefficient. The two maps
read the same old dense ring, including both actual u and v evaluators.
The same-side switch respects that restriction on the raw ambient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open UniversalResidual RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

def actualRawResidualToFirstRatio (J : Finset (Fin 4)) :
    WholeRawResidualAmbient K J →+* ActualRawMixedFrameAmbient K J :=
  residualCoefficientMap (FirstUProduct K) (FirstRawProjectiveReciprocal K) (firstRawProjectiveRead K) J

theorem actualRawResidualToFirstRatio_read (J : Finset (Fin 4)) (a : FirstOriginalReciprocalRawFour K) :
    actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J a) =
      openRead (FirstRawProjectiveReciprocal K) J (MvPolynomial.map (firstRawProjectiveRead K) a) :=
  residualCoefficientMap_read (FirstUProduct K) (FirstRawProjectiveReciprocal K) (firstRawProjectiveRead K) J a

theorem actualRawResidualToFirstRatio_switch (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (actualRawResidualToFirstRatio K J).comp (partialSwitch (FirstUProduct K) J L) =
      (actualRawMixedResidual K J L).comp (actualRawResidualToFirstRatio K J) :=
  residualCoefficientMap_same_switch (FirstUProduct K) (FirstRawProjectiveReciprocal K)
    (firstRawProjectiveRead K) J L hL

variable [CharZero K]

private theorem actualRawResidualToFirstRatio_v_read (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    actualRawMixedVFrameDense K f J (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J a)) =
      wholeRawSameSideDense K true f J (openRead (FirstUProduct K) J a) := by
  rw [actualRawResidualToFirstRatio_read, actualRawMixedVFrameDense_original, wholeRawSameSideDense_original]
  exact DFunLike.congr_fun (originalRawReciprocalVFrameDense_original K f) a

private theorem actualRawResidualToFirstRatio_u_read (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : FirstOriginalReciprocalRawFour K) :
    actualRawMixedUFrameDense K f J (actualRawResidualToFirstRatio K J (openRead (FirstUProduct K) J a)) =
      wholeRawSameSideDense K false f J (openRead (FirstUProduct K) J a) := by
  rw [actualRawResidualToFirstRatio_read, actualRawMixedUFrameDense_original, wholeRawSameSideDense_original]
  exact DFunLike.congr_fun (originalRawReciprocalUFrameDense_original K f) a

theorem actualRawResidualToFirstRatio_v_dense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedVFrameDense K f J).comp (actualRawResidualToFirstRatio K J) = wholeRawSameSideDense K true f J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  exact RingHom.ext (actualRawResidualToFirstRatio_v_read K f J)

theorem actualRawResidualToFirstRatio_u_dense (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawMixedUFrameDense K f J).comp (actualRawResidualToFirstRatio K J) = wholeRawSameSideDense K false f J := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator (FirstUProduct K) J))
  exact RingHom.ext (actualRawResidualToFirstRatio_u_read K f J)

theorem actualRawResidualToFirstRatio_same_dense (s : Bool) (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (actualRawProjectiveFrameDense K ⟨s, f⟩ J).comp (actualRawResidualToFirstRatio K J) =
      wholeRawSameSideDense K s f J := by
  cases s
  · rw [actualRawProjectiveFrameDense_literal_u]
    exact actualRawResidualToFirstRatio_u_dense K f J
  · rw [actualRawProjectiveFrameDense_literal_v]
    exact actualRawResidualToFirstRatio_v_dense K f J

#print axioms actualRawResidualToFirstRatio_read
#print axioms actualRawResidualToFirstRatio_switch
#print axioms actualRawResidualToFirstRatio_same_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
